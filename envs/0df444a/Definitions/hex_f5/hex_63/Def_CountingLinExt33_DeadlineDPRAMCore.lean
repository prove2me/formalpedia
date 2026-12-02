-- Prove2me | Definitions.hex_f5.hex_63.Def_CountingLinExt33_DeadlineDPRAMCore
-- name    : CountingLinExt33_DeadlineDPRAMCore
-- status  : Definition
-- author  : @ogiekako
-- created : 2026-12-01T13:59:47.711714+00:00
-- url     : https://prove2.me/theorems/f563df33-eca9-545c-a071-18cfd246abba
-- title:
--   Core RAM Hoare proofs (Floyd-Warshall and setup) for deadline DP
-- statement:
--   Proves Hoare triples for basic RAM block operations, in-place Floyd-Warshall transitive closure (`progFloydWarshall`), and deadline DP memory initialization (`progSetupDP`).
-- source:
--   STOC 2027 submission #725, Counting Linear Extensions Faster than 2^n, Sections 3-5

import Mathlib
import Definitions.hex_e6.hex_66.Def_CountingLinExt33_RAMLib
import Definitions.hex_37.hex_31.Def_CountingLinExt33_DeadlineDPAlgo
import Definitions.hex_23.hex_0a.Def_CountingLinExt33_DeadlineDPRAM

set_option autoImplicit false

/-!
# Core Hoare Proofs for `DeadlineDPRAM` (`DeadlineDPRAMCore`)

Proves Hoare triples for:
1. Basic combinators (`stmtZeroBlock`, `stmtCopyBlock`, `stmtMul`, `stmtEq`)
2. In-place Floyd-Warshall (`progFloydWarshall`)
3. Augmented adjacency + closure + acyclicity check (`progBuildAugAndClose`)
4. `(n + 1)`-ary trie + linked-list upsert (`progTrieUpsert`)
-/

namespace DeadlineDPRAM

open MinrankTW CountingLinExt33 CountingLinExt33.Main RAMLib DeadlineDP
open scoped Classical BigOperators

/-! ## Helper Length Lemmas & Memory Predicates -/

@[simp] lemma arrayLoad_len (dst baseR idx tmp : ℕ) :
    (Stmt.arrayLoad dst baseR idx tmp).len = 2 := rfl

@[simp] lemma arrayStore_len (baseR idx val tmp : ℕ) :
    (Stmt.arrayStore baseR idx val tmp).len = 2 := rfl

@[simp] lemma mov_len (rZ dst src : ℕ) : (Stmt.mov rZ dst src).len = 1 := rfl
@[simp] lemma inc_len (r1 r : ℕ) : (Stmt.inc r1 r).len = 1 := rfl
@[simp] lemma dec_len (r1 r : ℕ) : (Stmt.dec r1 r).len = 1 := rfl
@[simp] lemma ifNz_len (rZ r : ℕ) (t e : Stmt) :
    (Stmt.ifNz rZ r t e).len = 2 + t.len + e.len := rfl
@[simp] lemma forRange_len (rZ r1 idx rem lim : ℕ) (body : Stmt) :
    (Stmt.forRange rZ r1 idx rem lim body).len = 4 + (body.len + 2) := by
  simp [Stmt.forRange, Stmt.len, Stmt.mov, Stmt.inc, Stmt.dec]; omega

/-- All memory cells are bounded by `valBound n`. -/
def MemB (n : ℕ) (m : ℕ → ℕ) : Prop :=
  ∀ r, m r ≤ valBound n

lemma memB_update {n : ℕ} {m : ℕ → ℕ} (hm : MemB n m) {r v : ℕ} (hv : v ≤ valBound n) :
    MemB n (Function.update m r v) := by
  intro a
  by_cases h : a = r
  · subst h; simp [hv]
  · simp [h, hm a]

lemma valBound_ge_1000 (n : ℕ) : 1000 ≤ valBound n := by
  have := valBound_ge_heapBase n; have := heapBase_ge n; omega

lemma reg_le_B {r n : ℕ} (h : r ≤ 55) : r ≤ valBound n := by
  have := valBound_ge_1000 n; omega

lemma reg_ne_ge64 {r a : ℕ} (h : r ≤ 55) (ha : 64 ≤ a) : r ≠ a := by omega
lemma ge64_ne_reg {r a : ℕ} (h : r ≤ 55) (ha : 64 ≤ a) : a ≠ r := by omega

/-- Static scalar & input-matrix invariant preserved throughout `progDFSRun` / `progDPRun`. -/
structure StaticInv (n : ℕ) (R : Fin n → Fin n → Bool) (B : Finset (Fin n)) (m : ℕ → ℕ) : Prop where
  memB     : MemB n m
  rN_eq    : m rN = n
  rZ_eq    : m rZ = 0
  r1_eq    : m r1 = 1
  rNN_eq   : m rNN = n * n
  rNp1_eq  : m rNp1 = n + 1
  r2N_eq   : m r2N = 2 * n
  rKL_eq   : m rKeyLen = 2 * n + 1
  rRW_eq   : m rRecW = 2 * n + 3
  rBR_eq   : m rBaseR = baseR n
  rBB_eq   : m rBaseB = baseB n
  rBA_eq   : m rBaseAct = baseAct n
  rBG_eq   : m rBaseG = baseG n
  rBC_eq   : m rBaseCh = baseCh n
  rBQ_eq   : m rBaseQ = baseQ n
  rBK_eq   : m rBaseKey = baseKey n
  rHB_eq   : m rHeapBase = heapBase n
  R_mat    : ∀ i j : Fin n, m (baseR n + i.val * n + j.val) = if R i j then 1 else 0
  B_ind    : ∀ v : Fin n, m (baseB n + v.val) = if v ∈ B then 1 else 0

lemma staticInv_frame {n : ℕ} {R : Fin n → Fin n → Bool} {B : Finset (Fin n)} {m m' : ℕ → ℕ}
    (hs : StaticInv n R B m) (hmB' : MemB n m')
    (hreg : ∀ r, (r ≤ 16 ∧ r ≠ rAns ∧ r ≠ rActLen) ∨ r = r2N → m' r = m r)
    (hRB : ∀ a, baseR n ≤ a → a < baseAct n → m' a = m a) :
    StaticInv n R B m' := by
  refine ⟨hmB',
    by rw [hreg rN (by left; decide), hs.rN_eq],
    by rw [hreg rZ (by left; decide), hs.rZ_eq],
    by rw [hreg r1 (by left; decide), hs.r1_eq],
    by rw [hreg rNN (by left; decide), hs.rNN_eq],
    by rw [hreg rNp1 (by left; decide), hs.rNp1_eq],
    by rw [hreg r2N (by right; rfl), hs.r2N_eq],
    by rw [hreg rKeyLen (by left; decide), hs.rKL_eq],
    by rw [hreg rRecW (by left; decide), hs.rRW_eq],
    by rw [hreg rBaseR (by left; decide), hs.rBR_eq],
    by rw [hreg rBaseB (by left; decide), hs.rBB_eq],
    by rw [hreg rBaseAct (by left; decide), hs.rBA_eq],
    by rw [hreg rBaseG (by left; decide), hs.rBG_eq],
    by rw [hreg rBaseCh (by left; decide), hs.rBC_eq],
    by rw [hreg rBaseQ (by left; decide), hs.rBQ_eq],
    by rw [hreg rBaseKey (by left; decide), hs.rBK_eq],
    by rw [hreg rHeapBase (by left; decide), hs.rHB_eq],
    fun i j => ?_, fun v => ?_⟩
  · have hlt : i.val * n + j.val < n * n := by
      have h1 : (i.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n i.isLt
      rw [Nat.add_mul, one_mul] at h1; have := j.isLt; omega
    have ha1 : baseR n ≤ baseR n + i.val * n + j.val := by omega
    have ha2 : baseR n + i.val * n + j.val < baseAct n := by unfold baseR baseAct; omega
    rw [hRB _ ha1 ha2, hs.R_mat i j]
  · have hv := v.isLt
    have ha1 : baseR n ≤ baseB n + v.val := by unfold baseR baseB; omega
    have ha2 : baseB n + v.val < baseAct n := by unfold baseB baseAct; omega
    rw [hRB _ ha1 ha2, hs.B_ind v]

/-! ## Section 1: Combinator Hoare Triples -/

lemma hoare_zeroBlock {P : List Instr} {base n baseReg lenReg idx rem tmp N baseAddr : ℕ}
    (hb_le : baseReg ≤ 55) (hl_le : lenReg ≤ 55) (hi_le : idx ≤ 55) (hr_le : rem ≤ 55) (ht_le : tmp ≤ 55)
    (hbl : base + 10 ≤ valBound n)
    (hne_ir : idx ≠ rem) (hne_iZ : idx ≠ rZ) (hne_i1 : idx ≠ r1)
    (hne_rZ : rem ≠ rZ) (hne_r1 : rem ≠ r1)
    (hne_li : lenReg ≠ idx) (hne_lr : lenReg ≠ rem)
    (hne_bi : baseReg ≠ idx) (hne_br : baseReg ≠ rem)
    (hne_ti : tmp ≠ idx) (hne_tr : tmp ≠ rem) (hne_tl : tmp ≠ lenReg)
    (hne_tb : tmp ≠ baseReg) (hne_tZ : tmp ≠ rZ) (hne_t1 : tmp ≠ r1)
    (hba_ge : 64 ≤ baseAddr) (hba_le : baseAddr + N ≤ valBound n)
    {m0 : ℕ → ℕ} :
    Hoare P base (valBound n) (stmtZeroBlock baseReg lenReg idx rem tmp)
      (fun m => MemB n m ∧ m rZ = 0 ∧ m r1 = 1 ∧ m baseReg = baseAddr ∧ m lenReg = N ∧
        ∀ a, m a = m0 a)
      (fun m => MemB n m ∧ m rZ = 0 ∧ m r1 = 1 ∧ m baseReg = baseAddr ∧ m lenReg = N ∧
        (∀ k < N, m (baseAddr + k) = 0) ∧
        (∀ a, a ≠ idx → a ≠ rem → a ≠ tmp → (a < baseAddr ∨ baseAddr + N ≤ a) → m a = m0 a))
      (6 * N + 3) := by
  have hB1000 := valBound_ge_1000 n
  have hrZ : rZ = 1 := rfl; have hr1 : r1 = 2 := rfl
  have hfor := Hoare.forRange (P := P) (base := base) (rZ := rZ) (r1 := r1)
    (idx := idx) (rem := rem) (lim := lenReg) (B := valBound n) (N := N) (stepCap := 2)
    (body := .arrayStore baseReg idx rZ tmp)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp; omega)
    hne_ir hne_iZ hne_i1 hne_rZ hne_r1 hne_li
    (Inv := fun k m => MemB n m ∧ m baseReg = baseAddr ∧ m lenReg = N ∧
      (∀ j < k, m (baseAddr + j) = 0) ∧
      (∀ a, a ≠ idx → a ≠ rem → a ≠ tmp → (a < baseAddr ∨ baseAddr + k ≤ a) → m a = m0 a))
    (hInv_init := fun m ⟨hmB, hmb, hml, h0, hfr⟩ _ _ _ => by
      refine ⟨memB_update (memB_update hmB (by omega)) (by omega), ?_, ?_, fun _ hj => by omega, ?_⟩
      · simp [hne_br, hne_bi, hmb]
      · simp [hne_lr, hne_li, hml]
      · intro a hai har hat hout
        simp [hai, har, hfr a hai har hat hout])
    (hInv_step := fun k hk m ⟨hmB, hmb, hml, h0, hfr⟩ _ _ _ _ => by
      refine ⟨memB_update (memB_update hmB (by omega)) (by omega), ?_, ?_, ?_, ?_⟩
      · simp [hne_br, hne_bi, hmb]
      · simp [hne_lr, hne_li, hml]
      · intro j hj
        have hne1 : baseAddr + j ≠ idx := by omega
        have hne2 : baseAddr + j ≠ rem := by omega
        simp [hne2, hne1, h0 j hj]
      · intro a hai har hat hout
        simp [hai, har, hfr a hai har hat hout])
    (hbody := fun k hk hc m ⟨⟨hmB, hmb, hml, h0, hfr⟩, hmi, hmrem, hmZ, hm1⟩ => by
      have he := Exec.arrayStore (P := P) (B := valBound n) (m := m) hc
        (by omega) (by omega) (by omega) (by omega) hne_tZ
        (by rw [hmb]; omega) (by rw [hmi]; omega) (by rw [hmZ]; omega) (by rw [hmb, hmi]; omega)
      rw [hmb, hmi, hmZ] at he
      refine ⟨_, 2, le_rfl, he, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
      · exact memB_update (memB_update hmB (by omega)) (by omega)
      · have hne1 : baseReg ≠ baseAddr + k := by omega
        simp [hne1, hne_tb.symm, hmb]
      · have hne1 : lenReg ≠ baseAddr + k := by omega
        simp [hne1, hne_tl.symm, hml]
      · intro j hj
        by_cases hjk : j = k
        · subst hjk; simp
        · have hne1 : baseAddr + j ≠ baseAddr + k := by omega
          have hne2 : baseAddr + j ≠ tmp := by omega
          rw [Function.update_of_ne hne1, Function.update_of_ne hne2, h0 j (by omega)]
      · intro a hai har hat hout
        have hne1 : a ≠ baseAddr + k := by omega
        simp [hne1, hat, hfr a hai har hat (by omega)]
      · have hne1 : idx ≠ baseAddr + k := by omega
        simp [hne1, hne_ti.symm, hmi]
      · have hne1 : rem ≠ baseAddr + k := by omega
        simp [hne1, hne_tr.symm, hmrem]
      · have hne1 : rZ ≠ baseAddr + k := by omega
        simp [hne1, hne_tZ.symm, hmZ]
      · have hne1 : r1 ≠ baseAddr + k := by omega
        simp [hne1, hne_t1.symm, hm1])
  exact hfor.weaken
    (fun m ⟨hmB, hmZ, hm1, hmb, hml, h0⟩ =>
      ⟨⟨hmB, hmb, hml, fun _ h => by omega, fun a _ _ _ _ => h0 a⟩, hml, hmZ, hm1⟩)
    (fun m ⟨⟨hmB, hmb, hml, h0, hfr⟩, _, _, hmZ, hm1⟩ =>
      ⟨hmB, hmZ, hm1, hmb, hml, h0, hfr⟩)
    (by omega)

lemma hoare_copyBlock {P : List Instr} {base n srcReg dstReg lenReg idx rem tVal tAddr N srcAddr dstAddr : ℕ}
    (hs_le : srcReg ≤ 55) (hd_le : dstReg ≤ 55) (hl_le : lenReg ≤ 55)
    (hi_le : idx ≤ 55) (hr_le : rem ≤ 55) (htv_le : tVal ≤ 55) (hta_le : tAddr ≤ 55)
    (hbl : base + 12 ≤ valBound n)
    (hne_ir : idx ≠ rem) (hne_iZ : idx ≠ rZ) (hne_i1 : idx ≠ r1)
    (hne_rZ : rem ≠ rZ) (hne_r1 : rem ≠ r1)
    (hne_li : lenReg ≠ idx) (hne_lr : lenReg ≠ rem)
    (hne_si : srcReg ≠ idx) (hne_sr : srcReg ≠ rem)
    (hne_di : dstReg ≠ idx) (hne_dr : dstReg ≠ rem)
    (hne_tvi : tVal ≠ idx) (hne_tvr : tVal ≠ rem) (hne_tvl : tVal ≠ lenReg)
    (hne_tvs : tVal ≠ srcReg) (hne_tvd : tVal ≠ dstReg) (hne_tvZ : tVal ≠ rZ) (hne_tv1 : tVal ≠ r1)
    (hne_tai : tAddr ≠ idx) (hne_tar : tAddr ≠ rem) (hne_tal : tAddr ≠ lenReg)
    (hne_tas : tAddr ≠ srcReg) (hne_tad : tAddr ≠ dstReg) (hne_taZ : tAddr ≠ rZ) (hne_ta1 : tAddr ≠ r1)
    (hne_tatv : tAddr ≠ tVal)
    (hsa_ge : 64 ≤ srcAddr) (hda_ge : 64 ≤ dstAddr)
    (hsa_le : srcAddr + N ≤ valBound n) (hda_le : dstAddr + N ≤ valBound n)
    (hdisj : srcAddr + N ≤ dstAddr ∨ dstAddr + N ≤ srcAddr)
    {m0 : ℕ → ℕ} :
    Hoare P base (valBound n) (stmtCopyBlock srcReg dstReg lenReg idx rem tVal tAddr)
      (fun m => MemB n m ∧ m rZ = 0 ∧ m r1 = 1 ∧ m srcReg = srcAddr ∧ m dstReg = dstAddr ∧ m lenReg = N ∧
        ∀ a, m a = m0 a)
      (fun m => MemB n m ∧ m rZ = 0 ∧ m r1 = 1 ∧ m srcReg = srcAddr ∧ m dstReg = dstAddr ∧ m lenReg = N ∧
        (∀ k < N, m (dstAddr + k) = m0 (srcAddr + k)) ∧
        (∀ a, a ≠ idx → a ≠ rem → a ≠ tVal → a ≠ tAddr → (a < dstAddr ∨ dstAddr + N ≤ a) → m a = m0 a))
      (8 * N + 3) := by
  have hB1000 := valBound_ge_1000 n
  have hrZ : rZ = 1 := rfl; have hr1 : r1 = 2 := rfl
  have hfor := Hoare.forRange (P := P) (base := base) (rZ := rZ) (r1 := r1)
    (idx := idx) (rem := rem) (lim := lenReg) (B := valBound n) (N := N) (stepCap := 4)
    (body := .seqs [.arrayLoad tVal srcReg idx tAddr, .arrayStore dstReg idx tVal tAddr])
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [Stmt.seqs, Stmt.len]; omega)
    hne_ir hne_iZ hne_i1 hne_rZ hne_r1 hne_li
    (Inv := fun k m => MemB n m ∧ m srcReg = srcAddr ∧ m dstReg = dstAddr ∧ m lenReg = N ∧
      (∀ j < k, m (dstAddr + j) = m0 (srcAddr + j)) ∧
      (∀ a, a ≠ idx → a ≠ rem → a ≠ tVal → a ≠ tAddr → (a < dstAddr ∨ dstAddr + k ≤ a) → m a = m0 a))
    (hInv_init := fun m ⟨hmB, hms, hmd, hml, _, hfr⟩ _ _ _ => by
      refine ⟨memB_update (memB_update hmB (by omega)) (by omega), ?_, ?_, ?_, fun _ h => by omega, ?_⟩
      · simp [hne_sr, hne_si, hms]
      · simp [hne_dr, hne_di, hmd]
      · simp [hne_lr, hne_li, hml]
      · intro a hai har hatv hata hout
        simp [hai, har, hfr a hai har hatv hata (by omega)])
    (hInv_step := fun k hk m ⟨hmB, hms, hmd, hml, hcp, hfr⟩ _ _ _ _ => by
      refine ⟨memB_update (memB_update hmB (by omega)) (by omega), ?_, ?_, ?_, ?_, ?_⟩
      · simp [hne_sr, hne_si, hms]
      · simp [hne_dr, hne_di, hmd]
      · simp [hne_lr, hne_li, hml]
      · intro j hj
        have hne1 : dstAddr + j ≠ idx := by omega
        have hne2 : dstAddr + j ≠ rem := by omega
        simp [hne2, hne1, hcp j hj]
      · intro a hai har hatv hata hout
        simp [hai, har, hfr a hai har hatv hata hout])
    (hbody := fun k hk hc m ⟨⟨hmB, hms, hmd, hml, hcp, hfr⟩, hmi, hmrem, hmZ, hm1⟩ => by
      simp only [Stmt.seqs] at hc
      have hsrc_eq : m (srcAddr + k) = m0 (srcAddr + k) :=
        hfr (srcAddr + k) (by omega) (by omega) (by omega) (by omega) (by omega)
      have he1 := Exec.arrayLoad (P := P) (B := valBound n) (m := m) hc.seq_left
        (by omega) (by omega) (by omega) (by omega)
        (by rw [hms]; omega) (by rw [hmi]; omega) (by rw [hms, hmi]; omega)
        (hmB _) (by rw [hms, hmi]; omega)
      rw [hms, hmi, hsrc_eq] at he1
      let m₁ := Function.update (Function.update m tAddr (srcAddr + k)) tVal (m0 (srcAddr + k))
      have hm1B : MemB n m₁ := memB_update (memB_update hmB (by omega)) (by rw [← hsrc_eq]; exact hmB _)
      have hm1d : m₁ dstReg = dstAddr := by simp [m₁, hne_tvd.symm, hne_tad.symm, hmd]
      have hm1i : m₁ idx = k := by simp [m₁, hne_tvi.symm, hne_tai.symm, hmi]
      have hm1tv : m₁ tVal = m0 (srcAddr + k) := by simp [m₁]
      have he2 := Exec.arrayStore (P := P) (B := valBound n) (m := m₁)
        (by simpa [arrayLoad_len] using hc.seq_right)
        (by omega) (by omega) (by omega) (by omega) hne_tatv
        (by rw [hm1d]; omega) (by rw [hm1i]; omega) (hm1B _) (by rw [hm1d, hm1i]; omega)
      rw [hm1d, hm1i, hm1tv] at he2
      let m₂ := Function.update (Function.update m₁ tAddr (dstAddr + k)) (dstAddr + k) (m0 (srcAddr + k))
      have hseq : Exec P (base + 3) (Stmt.seqs [.arrayLoad tVal srcReg idx tAddr, .arrayStore dstReg idx tVal tAddr]).len
          (valBound n) m m₂ 4 := by
        simpa [Stmt.seqs, Stmt.len] using he1.seq he2
      refine ⟨m₂, 4, le_rfl, hseq, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
      · exact memB_update (memB_update hm1B (by omega)) (by rw [← hsrc_eq]; exact hmB _)
      · have h1 : srcReg ≠ dstAddr + k := by omega
        simp [m₂, m₁, h1, hne_tas.symm, hne_tvs.symm, hms]
      · have h1 : dstReg ≠ dstAddr + k := by omega
        simp [m₂, m₁, h1, hne_tad.symm, hne_tvd.symm, hmd]
      · have h1 : lenReg ≠ dstAddr + k := by omega
        simp [m₂, m₁, h1, hne_tal.symm, hne_tvl.symm, hml]
      · intro j hj
        by_cases hjk : j = k
        · subst hjk; simp [m₂]
        · have h1 : dstAddr + j ≠ dstAddr + k := by omega
          have h2 : dstAddr + j ≠ tAddr := by omega
          have h3 : dstAddr + j ≠ tVal := by omega
          dsimp only [m₂, m₁]
          rw [Function.update_of_ne h1, Function.update_of_ne h2,
              Function.update_of_ne h3, Function.update_of_ne h2, hcp j (by omega)]
      · intro a hai har hatv hata hout
        have h1 : a ≠ dstAddr + k := by omega
        simp [m₂, m₁, h1, hata, hatv, hfr a hai har hatv hata (by omega)]
      · have h1 : idx ≠ dstAddr + k := by omega
        simp [m₂, m₁, h1, hne_tai.symm, hne_tvi.symm, hmi]
      · have h1 : rem ≠ dstAddr + k := by omega
        simp [m₂, m₁, h1, hne_tar.symm, hne_tvr.symm, hmrem]
      · have h1 : rZ ≠ dstAddr + k := by omega
        simp [m₂, m₁, h1, hne_taZ.symm, hne_tvZ.symm, hmZ]
      · have h1 : r1 ≠ dstAddr + k := by omega
        simp [m₂, m₁, h1, hne_ta1.symm, hne_tv1.symm, hm1])
  exact hfor.weaken
    (fun m ⟨hmB, hmZ, hm1, hms, hmd, hml, h0⟩ =>
      ⟨⟨hmB, hms, hmd, hml, fun _ h => by omega, fun a _ _ _ _ _ => h0 a⟩, hml, hmZ, hm1⟩)
    (fun m ⟨⟨hmB, hms, hmd, hml, hcp, hfr⟩, _, _, hmZ, hm1⟩ =>
      ⟨hmB, hmZ, hm1, hms, hmd, hml, hcp, hfr⟩)
    (by omega)

lemma hoare_mul {P : List Instr} {base n dst a b idx rem A Bv : ℕ}
    (hd_le : dst ≤ 55) (ha_le : a ≤ 55) (hb_le : b ≤ 55) (hi_le : idx ≤ 55) (hr_le : rem ≤ 55)
    (hbl : base + 12 ≤ valBound n)
    (hne_ir : idx ≠ rem) (hne_iZ : idx ≠ rZ) (hne_i1 : idx ≠ r1)
    (hne_rZ : rem ≠ rZ) (hne_r1 : rem ≠ r1)
    (hne_bi : b ≠ idx) (hne_br : b ≠ rem) (hne_bd : b ≠ dst)
    (hne_ai : a ≠ idx) (hne_ar : a ≠ rem) (hne_ad : a ≠ dst)
    (hne_di : dst ≠ idx) (hne_dr : dst ≠ rem) (hne_dZ : dst ≠ rZ) (hne_d1 : dst ≠ r1)
    (hA : A ≤ valBound n) (hBv : Bv ≤ valBound n) (hAB : A * Bv ≤ valBound n)
    {m0 : ℕ → ℕ} :
    Hoare P base (valBound n) (stmtMul dst a b idx rem)
      (fun m => MemB n m ∧ m rZ = 0 ∧ m r1 = 1 ∧ m a = A ∧ m b = Bv ∧ ∀ r, m r = m0 r)
      (fun m => MemB n m ∧ m rZ = 0 ∧ m r1 = 1 ∧ m dst = A * Bv ∧
        ∀ r, r ≠ dst → r ≠ idx → r ≠ rem → m r = m0 r)
      (5 * Bv + 4) := by
  have hB1000 := valBound_ge_1000 n
  have hrZ : rZ = 1 := rfl; have hr1 : r1 = 2 := rfl
  have h1 : Hoare P base (valBound n) (.const dst 0)
      (fun m => MemB n m ∧ m rZ = 0 ∧ m r1 = 1 ∧ m a = A ∧ m b = Bv ∧ ∀ r, m r = m0 r)
      (fun m => MemB n m ∧ m rZ = 0 ∧ m r1 = 1 ∧ m a = A ∧ m b = Bv ∧ m dst = 0 ∧
        ∀ r, r ≠ dst → m r = m0 r) 1 := by
    intro hc m ⟨hmB, hmZ, hm1, hma, hmb, h0⟩
    refine ⟨_, 1, le_rfl, Exec.const hc (by omega) (by omega),
      memB_update hmB (by omega), by simp [hne_dZ.symm, hmZ], by simp [hne_d1.symm, hm1],
      by simp [hne_ad, hma], by simp [hne_bd, hmb], by simp,
      fun r hr => by simp [hr, h0 r]⟩
  have h2 := Hoare.forRange (P := P) (base := base + 1) (rZ := rZ) (r1 := r1)
    (idx := idx) (rem := rem) (lim := b) (B := valBound n) (N := Bv) (stepCap := 1)
    (body := .add dst dst a)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hBv
    (by simp [Stmt.len]; omega)
    hne_ir hne_iZ hne_i1 hne_rZ hne_r1 hne_bi
    (Inv := fun k m => MemB n m ∧ m a = A ∧ m b = Bv ∧ m dst = A * k ∧
      ∀ r, r ≠ dst → r ≠ idx → r ≠ rem → m r = m0 r)
    (hInv_init := fun m ⟨hmB, hma, hmb, hmd, hfr⟩ _ _ _ => by
      refine ⟨memB_update (memB_update hmB (by omega)) (by omega),
        by simp [hne_ar, hne_ai, hma], by simp [hne_br, hne_bi, hmb],
        by simp [hne_dr, hne_di, hmd], fun r h1 h2 h3 => by simp [h3, h2, hfr r h1 h2 h3]⟩)
    (hInv_step := fun k hk m ⟨hmB, hma, hmb, hmd, hfr⟩ _ _ _ _ => by
      refine ⟨memB_update (memB_update hmB (by omega)) (by omega),
        by simp [hne_ar, hne_ai, hma], by simp [hne_br, hne_bi, hmb],
        by simp [hne_dr, hne_di, hmd], fun r h1 h2 h3 => by simp [h3, h2, hfr r h1 h2 h3]⟩)
    (hbody := fun k hk hc m ⟨⟨hmB, hma, hmb, hmd, hfr⟩, hmi, hmrem, hmZ, hm1⟩ => by
      have hle : A * (k + 1) ≤ A * Bv := Nat.mul_le_mul_left A hk
      have he := Exec.add (P := P) (B := valBound n) (m := m) hc
        (by omega) (by omega) (by omega) (hmB _) (hmB _)
      rw [hmd, hma] at he
      have heq : A * k + A = A * (k + 1) := by ring
      rw [heq] at he
      refine ⟨_, 1, le_rfl, he, ⟨memB_update hmB (by omega),
        by simp [hne_ad, hma], by simp [hne_bd, hmb], by simp,
        fun r h1 h2 h3 => by simp [h1, hfr r h1 h2 h3]⟩,
        by simp [hne_di.symm, hmi], by simp [hne_dr.symm, hmrem],
        by simp [hne_dZ.symm, hmZ], by simp [hne_d1.symm, hm1]⟩)
  have h2' : Hoare P (base + 1) (valBound n) (.forRange rZ r1 idx rem b (.add dst dst a))
      (fun m => MemB n m ∧ m rZ = 0 ∧ m r1 = 1 ∧ m a = A ∧ m b = Bv ∧ m dst = 0 ∧
        ∀ r, r ≠ dst → m r = m0 r)
      (fun m => MemB n m ∧ m rZ = 0 ∧ m r1 = 1 ∧ m dst = A * Bv ∧
        ∀ r, r ≠ dst → r ≠ idx → r ≠ rem → m r = m0 r)
      (5 * Bv + 3) :=
    h2.weaken
      (fun m ⟨hmB, hmZ, hm1, hma, hmb, hmd, hfr⟩ =>
        ⟨⟨hmB, hma, hmb, by simpa using hmd, fun r h1 _ _ => hfr r h1⟩, hmb, hmZ, hm1⟩)
      (fun m ⟨⟨hmB, _, _, hmd, hfr⟩, _, _, hmZ, hm1⟩ => ⟨hmB, hmZ, hm1, hmd, hfr⟩)
      (by omega)
  exact (h1.seq h2').weaken (fun _ h => h) (fun _ h => h) (by omega)

lemma hoare_eq {P : List Instr} {base n dst rA rB t1 t2 A Bv : ℕ}
    (hd_le : dst ≤ 55) (ha_le : rA ≤ 55) (hb_le : rB ≤ 55) (ht1_le : t1 ≤ 55) (ht2_le : t2 ≤ 55)
    (hbl : base + 12 ≤ valBound n)
    (hne_t1Z : t1 ≠ rZ) (hne_t2Z : t2 ≠ rZ) (hne_dZ : dst ≠ rZ)
    (hne_t1A : t1 ≠ rA) (hne_t1B : t1 ≠ rB)
    (hne_dA : dst ≠ rA) (hne_dB : dst ≠ rB)
    (hne_t1d : t1 ≠ dst) (hne_t2d : t2 ≠ dst)
    {m0 : ℕ → ℕ} :
    Hoare P base (valBound n) (stmtEq dst rA rB t1 t2)
      (fun m => MemB n m ∧ m rZ = 0 ∧ m rA = A ∧ m rB = Bv ∧ ∀ r, m r = m0 r)
      (fun m => MemB n m ∧ m rZ = 0 ∧ m dst = (if A = Bv then 1 else 0) ∧
        ∀ r, r ≠ dst → r ≠ t1 → r ≠ t2 → m r = m0 r)
      8 := by
  have hB1000 := valBound_ge_1000 n
  have hrZ : rZ = 1 := rfl; have hr1 : r1 = 2 := rfl
  intro hc m ⟨hmB, hmZ, hmA, hmB', h0⟩
  unfold stmtEq at hc ⊢; simp only [Stmt.seqs] at hc
  have e1 := Exec.const (P := P) (B := valBound n) (m := m) hc.seq_left (by omega) (by omega)
  let m₁ := Function.update m dst 0
  have hm1B : MemB n m₁ := memB_update hmB (by omega)
  have hm1Z : m₁ rZ = 0 := by simp [m₁, hne_dZ.symm, hmZ]
  have hm1A : m₁ rA = A := by simp [m₁, hne_dA.symm, hmA]
  have hm1B' : m₁ rB = Bv := by simp [m₁, hne_dB.symm, hmB']
  have e2 := Exec.sub (P := P) (B := valBound n) (m := m₁) hc.seq_right.seq_left
    (by omega) (by omega) (by omega) (hm1B _) (hm1B _)
  rw [hm1A, hm1B'] at e2
  let m₂ := Function.update m₁ t1 (A - Bv)
  have hm2B : MemB n m₂ := memB_update hm1B (by have := hmB rA; rw [hmA] at this; omega)
  have hm2Z : m₂ rZ = 0 := by simp [m₂, hne_t1Z.symm, hm1Z]
  have hc_if1 := hc.seq_right.seq_right
  by_cases hAB : A - Bv = 0
  · have hc_th1 := hc_if1.ifZero_then
    have hm2A : m₂ rA = A := by simp [m₂, hne_t1A.symm, hm1A]
    have hm2B' : m₂ rB = Bv := by simp [m₂, hne_t1B.symm, hm1B']
    have e3 := Exec.sub (P := P) (B := valBound n) (m := m₂) hc_th1.seq_left
      (by omega) (by omega) (by omega) (hm2B _) (hm2B _)
    rw [hm2B', hm2A] at e3
    let m₃ := Function.update m₂ t2 (Bv - A)
    have hm3B : MemB n m₃ := memB_update hm2B (by have := hmB rB; rw [hmB'] at this; omega)
    have hm3Z : m₃ rZ = 0 := by simp [m₃, hne_t2Z.symm, hm2Z]
    have hc_if2 := hc_th1.seq_right
    by_cases hBA : Bv - A = 0
    · have heq : A = Bv := by omega
      have e4 := Exec.const (P := P) (B := valBound n) (m := m₃) hc_if2.ifZero_then (by omega) (by omega)
      have hif2 := Exec.ifZero_true (B := valBound n) (m := m₃) hc_if2 (by omega)
        (by simp [Stmt.len]; omega) (by simp [m₃, hBA]) e4
      have hif1 := Exec.ifZero_true (B := valBound n) (m := m₂) hc_if1 (by omega)
        (by simp [Stmt.seqs, Stmt.len]; omega) (by simp [m₂, hAB])
        (by simpa [Stmt.seqs, Stmt.len] using e3.seq hif2)
      refine ⟨_, 1 + (1 + (1 + (1 + (1 + 1)))), by omega,
        by simpa [Stmt.seqs, Stmt.len] using e1.seq (e2.seq hif1),
        memB_update hm3B (by omega), by simp [hne_dZ.symm, hm3Z], by simp [heq],
        fun r h1 h2 h3 => by simp [m₃, m₂, m₁, h1, h2, h3, h0 r]⟩
    · have hne : A ≠ Bv := by omega
      have hif2 := Exec.ifZero_false (B := valBound n) (m := m₃) hc_if2 (by omega) (by omega)
        (by simp [Stmt.len]; omega) (by simp [m₃, hBA]) (hm3B _) hm3Z Exec.nop
      have hif1 := Exec.ifZero_true (B := valBound n) (m := m₂) hc_if1 (by omega)
        (by simp [Stmt.seqs, Stmt.len]; omega) (by simp [m₂, hAB])
        (by simpa [Stmt.seqs, Stmt.len] using e3.seq hif2)
      refine ⟨m₃, 1 + (1 + (1 + (1 + (1 + 0 + 1)))), by omega,
        by simpa [Stmt.seqs, Stmt.len] using e1.seq (e2.seq hif1),
        hm3B, hm3Z, by simp [m₃, m₂, m₁, hne_t2d.symm, hne_t1d.symm, hne],
        fun r h1 h2 h3 => by simp [m₃, m₂, m₁, h1, h2, h3, h0 r]⟩
  · have hne : A ≠ Bv := by omega
    have hif1 := Exec.ifZero_false (B := valBound n) (m := m₂) hc_if1 (by omega) (by omega)
      (by simp [Stmt.seqs, Stmt.len]; omega) (by simp [m₂, hAB]) (hm2B _) hm2Z Exec.nop
    refine ⟨m₂, 1 + (1 + (1 + 0 + 1)), by omega,
      by simpa [Stmt.seqs, Stmt.len] using e1.seq (e2.seq hif1),
      hm2B, hm2Z, by simp [m₂, m₁, hne_t1d.symm, hne],
      fun r h1 h2 _ => by simp [m₂, m₁, h1, h2, h0 r]⟩

/-! ## Section 2: In-place Floyd-Warshall Hoare Triple -/

private def fwInnerJ : Stmt :=
  .forRange rZ r1 rK rKRem rN
    (.seqs [
      .arrayLoad rT4 rT0 rK rT5,
      .ifNz rZ rT4 (.arrayStore rT1 rK r1 rT6) .nop
    ])

private lemma hoare_fwInnerJ {P : List Instr} {base n baseMatReg matAddr k i : ℕ}
    {a0 : Fin n → Fin n → Bool} {m0 : ℕ → ℕ}
    (hk : k < n) (hi : i < n) (hbm_le : baseMatReg ≤ 29) (hbl : base + 25 ≤ valBound n)
    (hma_ge : 64 ≤ matAddr) (hma_le : matAddr + n * n ≤ valBound n)
    (hmik_t : fwPrefix a0 k ⟨i, hi⟩ ⟨k, hk⟩ = true) :
    let Frame (m : ℕ → ℕ) : Prop :=
      ∀ r, r < 30 ∨ (64 ≤ r ∧ (r < matAddr ∨ matAddr + n * n ≤ r)) ∨ (50 ≤ r ∧ r < 64) → m r = m0 r
    Hoare P base (valBound n) fwInnerJ
      (fun m => MemB n m ∧ m rN = n ∧ m rZ = 0 ∧ m r1 = 1 ∧ m baseMatReg = matAddr ∧
        m rI = k ∧ m rIRem = n - k ∧ m rJ = i ∧ m rJRem = n - i ∧
        m rT0 = matAddr + k * n ∧ m rT1 = matAddr + i * n ∧
        (∀ u v : Fin n, m (matAddr + u.val * n + v.val) =
          if (if u.val < i then fwPrefix a0 (k + 1) u v else fwPrefix a0 k u v) then 1 else 0) ∧
        Frame m)
      (fun m => MemB n m ∧ m rN = n ∧ m rZ = 0 ∧ m r1 = 1 ∧ m baseMatReg = matAddr ∧
        m rI = k ∧ m rIRem = n - k ∧ m rJ = i ∧ m rJRem = n - i ∧
        m rT0 = matAddr + k * n ∧ m rT1 = matAddr + i * n ∧
        (∀ u v : Fin n, m (matAddr + u.val * n + v.val) =
          if (if u.val < i + 1 then fwPrefix a0 (k + 1) u v else fwPrefix a0 k u v) then 1 else 0) ∧
        Frame m)
      (12 * n + 3) := by
  intro Frame
  have hB1000 := valBound_ge_1000 n
  have hrN : rN = 0 := rfl; have hrZ : rZ = 1 := rfl; have hr1 : r1 = 2 := rfl
  have hrI : rI = 30 := rfl; have hrIRem : rIRem = 31 := rfl
  have hrJ : rJ = 32 := rfl; have hrJRem : rJRem = 33 := rfl
  have hrK : rK = 34 := rfl; have hrKRem : rKRem = 35 := rfl
  have hrT0 : rT0 = 36 := rfl; have hrT1 : rT1 = 37 := rfl
  have hrT4 : rT4 = 40 := rfl; have hrT5 : rT5 = 41 := rfl; have hrT6 : rT6 = 42 := rfl
  have hkn_le : (k + 1) * n ≤ n * n := Nat.mul_le_mul_right n hk
  have hkn_eq : k * n + n = (k + 1) * n := by ring
  have hin_le : (i + 1) * n ≤ n * n := Nat.mul_le_mul_right n hi
  have hin_eq : i * n + n = (i + 1) * n := by ring
  have hn_le : n ≤ valBound n := by have := valBound_ge_heapBase n; unfold heapBase at this; omega
  have hforJ := Hoare.forRange (P := P) (base := base) (rZ := rZ) (r1 := r1)
    (idx := rK) (rem := rKRem) (lim := rN) (B := valBound n) (N := n) (stepCap := 8)
    (body := .seqs [.arrayLoad rT4 rT0 rK rT5, .ifNz rZ rT4 (.arrayStore rT1 rK r1 rT6) .nop])
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hn_le
    (by simp [Stmt.seqs, Stmt.len]; omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Inv := fun j m => MemB n m ∧ m rN = n ∧ m baseMatReg = matAddr ∧
      m rI = k ∧ m rIRem = n - k ∧ m rJ = i ∧ m rJRem = n - i ∧
      m rT0 = matAddr + k * n ∧ m rT1 = matAddr + i * n ∧
      (∀ u v : Fin n, m (matAddr + u.val * n + v.val) =
        if (if u.val < i ∨ (u.val = i ∧ v.val < j) then fwPrefix a0 (k + 1) u v else fwPrefix a0 k u v)
        then 1 else 0) ∧
      Frame m)
    (hInv_init := fun m ⟨hmB, hmN, hmb, hI, hIR, hJ, hJR, hT0, hT1, hmat, hfr⟩ _ _ _ => by
      refine ⟨memB_update (memB_update hmB (by omega)) hn_le,
        by simp [hmN], by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hmb,
        by simp [hI], by simp [hIR], by simp [hJ], by simp [hJR], by simp [hT0], by simp [hT1],
        fun u v => by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hmat u v,
        fun r hr => by rw [Function.update_of_ne (by rcases hr with h | h | h <;> omega), Function.update_of_ne (by rcases hr with h | h | h <;> omega)]; exact hfr r hr⟩)
    (hInv_step := fun j hj m ⟨hmB, hmN, hmb, hI, hIR, hJ, hJR, hT0, hT1, hmat, hfr⟩ _ _ _ _ => by
      refine ⟨memB_update (memB_update hmB (by omega)) (by omega),
        by simp [hmN], by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hmb,
        by simp [hI], by simp [hIR], by simp [hJ], by simp [hJR], by simp [hT0], by simp [hT1],
        fun u v => by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hmat u v,
        fun r hr => by rw [Function.update_of_ne (by rcases hr with h | h | h <;> omega), Function.update_of_ne (by rcases hr with h | h | h <;> omega)]; exact hfr r hr⟩)
    (hbody := fun j hj hcJ m ⟨⟨hmB, hmN, hmb, hI, hIR, hJ, hJR, hT0, hT1, hmat, hfr⟩, hmK, hmKRem, hmZ, hm1⟩ => by
      simp only [Stmt.seqs] at hcJ
      have hkj_lt : k * n + j < n * n := by rw [← hkn_eq] at hkn_le; omega
      have hij_lt : i * n + j < n * n := by rw [← hin_eq] at hin_le; omega
      have hm_kj : m (matAddr + k * n + j) = if fwPrefix a0 k ⟨k, hk⟩ ⟨j, hj⟩ then 1 else 0 := by
        have := hmat ⟨k, hk⟩ ⟨j, hj⟩; dsimp only at this; rw [this]
        by_cases hki : k < i
        · simp only [hki, true_or, ↓reduceIte, fwPrefix, hk, ↓reduceDIte, fwStep]
          cases hval : fwPrefix a0 k ⟨k, hk⟩ ⟨j, hj⟩ <;> simp [hval]
        · have hnot : ¬ (k < i ∨ k = i ∧ j < j) := by omega
          simp only [hnot, ↓reduceIte]
      have e_ld2 := Exec.arrayLoad (P := P) (B := valBound n) (m := m) hcJ.seq_left
        (by omega) (by omega) (by omega) (by omega)
        (by rw [hT0]; omega) (by rw [hmK]; omega) (by rw [hT0, hmK]; omega)
        (hmB _) (by rw [hT0, hmK]; omega)
      rw [hT0, hmK, hm_kj] at e_ld2
      let m_a := Function.update (Function.update m rT5 (matAddr + k * n + j)) rT4 (if fwPrefix a0 k ⟨k, hk⟩ ⟨j, hj⟩ then 1 else 0)
      have hmaB : MemB n m_a := memB_update (memB_update hmB (by omega)) (by split_ifs <;> omega)
      have hma_eq : ∀ r, r ≠ rT4 → r ≠ rT5 → m_a r = m r := fun r h1 h2 => by
        dsimp only [m_a]; rw [Function.update_of_ne h1, Function.update_of_ne h2]
      have hc_if2 : Contains P (base + 3 + 2) (.ifNz rZ rT4 (.arrayStore rT1 rK r1 rT6) .nop) := by
        simpa [Nat.add_assoc, arrayLoad_len] using hcJ.seq_right
      by_cases hmkj_t : fwPrefix a0 k ⟨k, hk⟩ ⟨j, hj⟩ = true
      · have hma_T1 : m_a rT1 = matAddr + i * n := by rw [hma_eq _ (by omega) (by omega), hT1]
        have hma_K : m_a rK = j := by rw [hma_eq _ (by omega) (by omega), hmK]
        have hma_1 : m_a r1 = 1 := by rw [hma_eq _ (by omega) (by omega), hm1]
        have e_st := Exec.arrayStore (P := P) (B := valBound n) (m := m_a) hc_if2.ifZero_else
          (by omega) (by omega) (by omega) (by omega) (by decide)
          (by rw [hma_T1]; omega) (by rw [hma_K]; omega) (by rw [hma_1]; omega)
          (by rw [hma_T1, hma_K]; omega)
        rw [hma_T1, hma_K, hma_1] at e_st
        let m_st := Function.update (Function.update m_a rT6 (matAddr + i * n + j)) (matAddr + i * n + j) 1
        have hif2 := Exec.ifZero_false (B := valBound n) (m := m_a) hc_if2 (by omega) (by omega)
          (by simp [Stmt.len]; omega) (by simp [m_a, hmkj_t]) (hmaB _)
          (by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                  hma_eq _ (by omega) (by omega), hmZ]) e_st
        have hseq : Exec P (base + 3)
            (Stmt.seqs [.arrayLoad rT4 rT0 rK rT5, .ifNz rZ rT4 (.arrayStore rT1 rK r1 rT6) .nop]).len
            (valBound n) m m_st (2 + (1 + 2 + 1)) := by
          simpa only [Stmt.seqs, Stmt.len, arrayLoad_len, ifNz_len, arrayStore_len] using e_ld2.seq hif2
        have hmst_eq : ∀ r, r ≠ matAddr + i * n + j → r ≠ rT6 → r ≠ rT4 → r ≠ rT5 → m_st r = m r :=
          fun r h1 h2 h3 h4 => by
            dsimp only [m_st]; rw [Function.update_of_ne h1, Function.update_of_ne h2, hma_eq r h3 h4]
        refine ⟨m_st, 2 + (1 + 2 + 1), by omega, hseq,
          ⟨memB_update (memB_update hmaB (by omega)) (by omega),
            by rw [hmst_eq _ (by omega) (by omega) (by omega) (by omega), hmN],
            by rw [hmst_eq _ (by omega) (by omega) (by omega) (by omega), hmb],
            by rw [hmst_eq _ (by omega) (by omega) (by omega) (by omega), hI],
            by rw [hmst_eq _ (by omega) (by omega) (by omega) (by omega), hIR],
            by rw [hmst_eq _ (by omega) (by omega) (by omega) (by omega), hJ],
            by rw [hmst_eq _ (by omega) (by omega) (by omega) (by omega), hJR],
            by rw [hmst_eq _ (by omega) (by omega) (by omega) (by omega), hT0],
            by rw [hmst_eq _ (by omega) (by omega) (by omega) (by omega), hT1],
            fun u v => ?_,
            fun r hr => by
              rw [hmst_eq r (by rcases hr with h | ⟨_, h | h⟩ | h <;> omega)
                (by rcases hr with h | h | h <;> omega)
                (by rcases hr with h | h | h <;> omega)
                (by rcases hr with h | h | h <;> omega), hfr r hr]⟩,
          by rw [hmst_eq _ (by omega) (by omega) (by omega) (by omega), hmK],
          by rw [hmst_eq _ (by omega) (by omega) (by omega) (by omega), hmKRem],
          by rw [hmst_eq _ (by omega) (by omega) (by omega) (by omega), hmZ],
          by rw [hmst_eq _ (by omega) (by omega) (by omega) (by omega), hm1]⟩
        · by_cases huv : u.val = i ∧ v.val = j
          · rcases huv with ⟨hui, hvj⟩
            have hu_eq : u = ⟨i, hi⟩ := Fin.ext hui
            have hv_eq : v = ⟨j, hj⟩ := Fin.ext hvj
            rw [hu_eq, hv_eq]; simp [m_st, fwPrefix, hk, fwStep, hmik_t, hmkj_t]
          · have hne : matAddr + u.val * n + v.val ≠ matAddr + i * n + j := by
              intro heq
              have h1 : n * u.val + v.val = n * i + j := by
                have : u.val * n + v.val = i * n + j := by omega
                linarith [Nat.mul_comm u.val n, Nat.mul_comm i n]
              have h2 : u.val = i := by
                have hdiv := congrArg (· / n) h1
                rw [Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
                    Nat.div_eq_of_lt v.isLt, Nat.div_eq_of_lt hj] at hdiv
                omega
              have h3 : v.val = j := by rw [h2] at h1; omega
              exact huv ⟨h2, h3⟩
            rw [hmst_eq _ hne (by omega) (by omega) (by omega), hmat u v]
            have hiff : (u.val < i ∨ u.val = i ∧ v.val < j + 1) ↔ (u.val < i ∨ u.val = i ∧ v.val < j) := by
              constructor
              · rintro (h | ⟨h1, h2⟩); · exact Or.inl h
                · exact Or.inr ⟨h1, by omega⟩
              · rintro (h | ⟨h1, h2⟩); · exact Or.inl h
                · exact Or.inr ⟨h1, by omega⟩
            simp only [hiff]
      · have hmkj_f : fwPrefix a0 k ⟨k, hk⟩ ⟨j, hj⟩ = false := Bool.eq_false_iff.mpr hmkj_t
        have hif2 := Exec.ifZero_true (B := valBound n) (m := m_a) hc_if2 (by omega)
          (by simp [Stmt.len]; omega) (by simp [m_a, hmkj_f]) Exec.nop
        have hseq : Exec P (base + 3)
            (Stmt.seqs [.arrayLoad rT4 rT0 rK rT5, .ifNz rZ rT4 (.arrayStore rT1 rK r1 rT6) .nop]).len
            (valBound n) m m_a (2 + (1 + 0)) := by
          simpa [Stmt.seqs, Stmt.len, Nat.add_assoc] using e_ld2.seq hif2
        refine ⟨m_a, 2 + (1 + 0), by omega, hseq,
          ⟨hmaB,
            by rw [hma_eq _ (by omega) (by omega), hmN],
            by rw [hma_eq _ (by omega) (by omega), hmb],
            by rw [hma_eq _ (by omega) (by omega), hI],
            by rw [hma_eq _ (by omega) (by omega), hIR],
            by rw [hma_eq _ (by omega) (by omega), hJ],
            by rw [hma_eq _ (by omega) (by omega), hJR],
            by rw [hma_eq _ (by omega) (by omega), hT0],
            by rw [hma_eq _ (by omega) (by omega), hT1],
            fun u v => ?_,
            fun r hr => by rw [hma_eq r (by rcases hr with h | h | h <;> omega) (by rcases hr with h | h | h <;> omega), hfr r hr]⟩,
          by rw [hma_eq _ (by omega) (by omega), hmK],
          by rw [hma_eq _ (by omega) (by omega), hmKRem],
          by rw [hma_eq _ (by omega) (by omega), hmZ],
          by rw [hma_eq _ (by omega) (by omega), hm1]⟩
        · rw [hma_eq _ (by omega) (by omega), hmat u v]
          by_cases huv : u.val = i ∧ v.val = j
          · rcases huv with ⟨hui, hvj⟩
            have hu_eq : u = ⟨i, hi⟩ := Fin.ext hui
            have hv_eq : v = ⟨j, hj⟩ := Fin.ext hvj
            rw [hu_eq, hv_eq]; simp [fwPrefix, hk, fwStep, hmkj_f]
          · have hiff : (u.val < i ∨ u.val = i ∧ v.val < j + 1) ↔ (u.val < i ∨ u.val = i ∧ v.val < j) := by
              constructor
              · rintro (h | ⟨h1, h2⟩); · exact Or.inl h
                · exact Or.inr ⟨h1, by omega⟩
              · rintro (h | ⟨h1, h2⟩); · exact Or.inl h
                · exact Or.inr ⟨h1, by omega⟩
            simp only [hiff])
  exact hforJ.weaken
    (fun m ⟨hmB, hmN, hmZ, hm1, hmb, hI, hIR, hJ, hJR, hT0, hT1, hmat, hfr⟩ =>
      ⟨⟨hmB, hmN, hmb, hI, hIR, hJ, hJR, hT0, hT1, fun u v => by simpa using hmat u v, hfr⟩, hmN, hmZ, hm1⟩)
    (fun m ⟨⟨hmB, hmN, hmb, hI, hIR, hJ, hJR, hT0, hT1, hmat, hfr⟩, _, _, hmZ, hm1⟩ =>
      ⟨hmB, hmN, hmZ, hm1, hmb, hI, hIR, hJ, hJR, hT0, hT1, fun u v => by
        rw [hmat u v]
        have hiff : (u.val < i ∨ u.val = i ∧ v.val < n) ↔ u.val < i + 1 := by have := v.isLt; omega
        simp only [hiff], hfr⟩)
    (by omega)

lemma hoare_floydWarshall {P : List Instr} {base n baseMatReg matAddr : ℕ}
    {a0 : Fin n → Fin n → Bool} {m0 : ℕ → ℕ}
    (hbm_le : baseMatReg ≤ 29) (hbl : base + 40 ≤ valBound n)
    (hma_ge : 64 ≤ matAddr) (hma_le : matAddr + n * n ≤ valBound n) :
    Hoare P base (valBound n) (progFloydWarshall baseMatReg)
      (fun m => MemB n m ∧ m rN = n ∧ m rZ = 0 ∧ m r1 = 1 ∧ m baseMatReg = matAddr ∧
        (∀ i j : Fin n, m (matAddr + i.val * n + j.val) = if a0 i j then 1 else 0) ∧
        ∀ r, m r = m0 r)
      (fun m => MemB n m ∧ m rN = n ∧ m rZ = 0 ∧ m r1 = 1 ∧ m baseMatReg = matAddr ∧
        (∀ i j : Fin n, m (matAddr + i.val * n + j.val) = if boolClosure a0 i j then 1 else 0) ∧
        ∀ r, r < 30 ∨ (64 ≤ r ∧ (r < matAddr ∨ matAddr + n * n ≤ r)) ∨ (50 ≤ r ∧ r < 64) → m r = m0 r)
      (12 * n * n * n + 20 * n * n + 20 * n + 10) := by
  have hB1000 := valBound_ge_1000 n
  have hrN : rN = 0 := rfl; have hrZ : rZ = 1 := rfl; have hr1 : r1 = 2 := rfl
  have hrI : rI = 30 := rfl; have hrIRem : rIRem = 31 := rfl
  have hrJ : rJ = 32 := rfl; have hrJRem : rJRem = 33 := rfl
  have hrK : rK = 34 := rfl; have hrKRem : rKRem = 35 := rfl
  have hrT0 : rT0 = 36 := rfl; have hrT1 : rT1 = 37 := rfl
  have hrT2 : rT2 = 38 := rfl; have hrT3 : rT3 = 39 := rfl
  have hrT4 : rT4 = 40 := rfl; have hrT5 : rT5 = 41 := rfl; have hrT6 : rT6 = 42 := rfl
  let Frame (m : ℕ → ℕ) : Prop :=
    ∀ r, r < 30 ∨ (64 ≤ r ∧ (r < matAddr ∨ matAddr + n * n ≤ r)) ∨ (50 ≤ r ∧ r < 64) → m r = m0 r
  have hmov : Hoare P base (valBound n) (.mov rZ rT0 baseMatReg)
      (fun m => MemB n m ∧ m rN = n ∧ m rZ = 0 ∧ m r1 = 1 ∧ m baseMatReg = matAddr ∧
        (∀ i j : Fin n, m (matAddr + i.val * n + j.val) = if a0 i j then 1 else 0) ∧
        Frame m)
      (fun m => MemB n m ∧ m rN = n ∧ m rZ = 0 ∧ m r1 = 1 ∧ m baseMatReg = matAddr ∧
        m rT0 = matAddr ∧
        (∀ i j : Fin n, m (matAddr + i.val * n + j.val) = if fwPrefix a0 0 i j then 1 else 0) ∧
        Frame m) 1 := by
    intro hc m ⟨hmB, hmN, hmZ, hm1, hmb, hmat, hfr⟩
    have he := Exec.mov (P := P) (B := valBound n) (m := m) hc
      (by omega) (by omega) (by omega) hmZ (by rw [hmb]; omega)
    rw [hmb] at he
    refine ⟨_, 1, le_rfl, he, memB_update hmB (by omega),
      by simp [hmN], by simp [hmZ], by simp [hm1],
      by rw [Function.update_of_ne (by omega)]; exact hmb,
      by simp, fun i j => by
        rw [Function.update_of_ne (by omega)]; exact hmat i j,
      fun r hr => by rw [Function.update_of_ne (by rcases hr with h | h | h <;> omega)]; exact hfr r hr⟩
  have hforK := Hoare.forRange (P := P) (base := base + 1) (rZ := rZ) (r1 := r1)
    (idx := rI) (rem := rIRem) (lim := rN) (B := valBound n) (N := n)
    (stepCap := 12 * n * n + 18 * n + 10)
    (body := .seqs [
      .mov rZ rT1 baseMatReg,
      .forRange rZ r1 rJ rJRem rN
        (.seqs [
          .arrayLoad rT2 rT1 rI rT3,
          .ifNz rZ rT2 fwInnerJ .nop,
          .add rT1 rT1 rN
        ]),
      .add rT0 rT0 rN
    ])
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by have := valBound_ge_heapBase n; unfold heapBase at this; omega)
    (by simp [fwInnerJ, Stmt.seqs, Stmt.len]; omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Inv := fun k m => MemB n m ∧ m rN = n ∧ m baseMatReg = matAddr ∧ m rT0 = matAddr + k * n ∧
      (∀ i j : Fin n, m (matAddr + i.val * n + j.val) = if fwPrefix a0 k i j then 1 else 0) ∧
      Frame m)
    (hInv_init := fun m ⟨hmB, hmN, hmb, hT0, hmat, hfr⟩ _ _ _ => by
      refine ⟨memB_update (memB_update hmB (by omega)) (by have := valBound_ge_heapBase n; unfold heapBase at this; omega),
        by simp [hmN], by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hmb,
        by simp [hT0], fun i j => by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hmat i j,
        fun r hr => by rw [Function.update_of_ne (by rcases hr with h | h | h <;> omega), Function.update_of_ne (by rcases hr with h | h | h <;> omega)]; exact hfr r hr⟩)
    (hInv_step := fun k hk m ⟨hmB, hmN, hmb, hT0, hmat, hfr⟩ _ _ _ _ => by
      refine ⟨memB_update (memB_update hmB (by have := valBound_ge_heapBase n; unfold heapBase at this; omega)) (by have := valBound_ge_heapBase n; unfold heapBase at this; omega),
        by simp [hmN], by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hmb,
        by simp [hT0], fun i j => by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hmat i j,
        fun r hr => by rw [Function.update_of_ne (by rcases hr with h | h | h <;> omega), Function.update_of_ne (by rcases hr with h | h | h <;> omega)]; exact hfr r hr⟩)
    (hbody := fun k hk hc m ⟨⟨hmB, hmN, hmb, hT0, hmat, hfr⟩, hmI, hmIRem, hmZ, hm1⟩ => by
      simp only [Stmt.seqs] at hc
      have hkn_le : (k + 1) * n ≤ n * n := Nat.mul_le_mul_right n hk
      have hkn_eq : k * n + n = (k + 1) * n := by ring
      have e_mov := Exec.mov (P := P) (B := valBound n) (m := m) hc.seq_left
        (by omega) (by omega) (by omega) hmZ (by rw [hmb]; omega)
      rw [hmb] at e_mov
      let m₁ := Function.update m rT1 matAddr
      have hforI := Hoare.forRange (P := P) (base := base + 4 + 1) (rZ := rZ) (r1 := r1)
        (idx := rJ) (rem := rJRem) (lim := rN) (B := valBound n) (N := n)
        (stepCap := 12 * n + 14)
        (body := .seqs [
          .arrayLoad rT2 rT1 rI rT3,
          .ifNz rZ rT2 fwInnerJ .nop,
          .add rT1 rT1 rN
        ])
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by have := valBound_ge_heapBase n; unfold heapBase at this; omega)
        (by simp [fwInnerJ, Stmt.seqs, Stmt.len]; omega)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (Inv := fun i m => MemB n m ∧ m rN = n ∧ m baseMatReg = matAddr ∧
          m rI = k ∧ m rIRem = n - k ∧ m rT0 = matAddr + k * n ∧ m rT1 = matAddr + i * n ∧
          (∀ u v : Fin n, m (matAddr + u.val * n + v.val) =
            if (if u.val < i then fwPrefix a0 (k + 1) u v else fwPrefix a0 k u v) then 1 else 0) ∧
          Frame m)
        (hInv_init := fun m ⟨hmB, hmN, hmb, hI, hIR, hT0, hT1, hmat, hfr⟩ _ _ _ => by
          refine ⟨memB_update (memB_update hmB (by omega)) (by have := valBound_ge_heapBase n; unfold heapBase at this; omega),
            by simp [hmN], by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hmb,
            by simp [hI], by simp [hIR], by simp [hT0], by simp [hT1],
            fun u v => by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hmat u v,
            fun r hr => by rw [Function.update_of_ne (by rcases hr with h | h | h <;> omega), Function.update_of_ne (by rcases hr with h | h | h <;> omega)]; exact hfr r hr⟩)
        (hInv_step := fun i hi m ⟨hmB, hmN, hmb, hI, hIR, hT0, hT1, hmat, hfr⟩ _ _ _ _ => by
          refine ⟨memB_update (memB_update hmB (by have := valBound_ge_heapBase n; unfold heapBase at this; omega)) (by have := valBound_ge_heapBase n; unfold heapBase at this; omega),
            by simp [hmN], by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hmb,
            by simp [hI], by simp [hIR], by simp [hT0], by simp [hT1],
            fun u v => by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hmat u v,
            fun r hr => by rw [Function.update_of_ne (by rcases hr with h | h | h <;> omega), Function.update_of_ne (by rcases hr with h | h | h <;> omega)]; exact hfr r hr⟩)
        (hbody := fun i hi hcI m ⟨⟨hmB, hmN, hmb, hI, hIR, hT0, hT1, hmat, hfr⟩, hmJ, hmJRem, hmZ, hm1⟩ => by
          simp only [Stmt.seqs] at hcI
          have hin_le : (i + 1) * n ≤ n * n := Nat.mul_le_mul_right n hi
          have hin_eq : i * n + n = (i + 1) * n := by ring
          have hik_lt : i * n + k < n * n := by rw [← hin_eq] at hin_le; omega
          have e_ld := Exec.arrayLoad (P := P) (B := valBound n) (m := m) hcI.seq_left
            (by omega) (by omega) (by omega) (by omega)
            (by rw [hT1]; omega) (by rw [hI]; omega) (by rw [hT1, hI]; omega)
            (hmB _) (by rw [hT1, hI]; omega)
          have hmik : m (matAddr + i * n + k) = if fwPrefix a0 k ⟨i, hi⟩ ⟨k, hk⟩ then 1 else 0 := by
            have := hmat ⟨i, hi⟩ ⟨k, hk⟩; simp at this; exact this
          rw [hT1, hI, hmik] at e_ld
          let m_ld := Function.update (Function.update m rT3 (matAddr + i * n + k)) rT2 (if fwPrefix a0 k ⟨i, hi⟩ ⟨k, hk⟩ then 1 else 0)
          have hmldB : MemB n m_ld := memB_update (memB_update hmB (by omega)) (by split_ifs <;> omega)
          have hmld_eq : ∀ r, r ≠ rT2 → r ≠ rT3 → m_ld r = m r := fun r h1 h2 => by
            dsimp only [m_ld]; rw [Function.update_of_ne h1, Function.update_of_ne h2]
          have hc_if : Contains P (base + 4 + 1 + 3 + 2) (.ifNz rZ rT2 fwInnerJ .nop) := by
            simpa [Nat.add_assoc, arrayLoad_len] using hcI.seq_right.seq_left
          have hbranch : ∃ m_br t_br, t_br ≤ 12 * n + 8 ∧
              Exec P (base + 4 + 1 + 3 + 2) (Stmt.ifNz rZ rT2 fwInnerJ .nop).len
                (valBound n) m_ld m_br t_br ∧
              MemB n m_br ∧ m_br rN = n ∧ m_br rZ = 0 ∧ m_br r1 = 1 ∧ m_br baseMatReg = matAddr ∧
              m_br rI = k ∧ m_br rIRem = n - k ∧ m_br rJ = i ∧ m_br rJRem = n - i ∧
              m_br rT0 = matAddr + k * n ∧ m_br rT1 = matAddr + i * n ∧
              (∀ u v : Fin n, m_br (matAddr + u.val * n + v.val) =
                if (if u.val < i + 1 then fwPrefix a0 (k + 1) u v else fwPrefix a0 k u v) then 1 else 0) ∧
              Frame m_br := by
            by_cases hmik_t : fwPrefix a0 k ⟨i, hi⟩ ⟨k, hk⟩ = true
            · rcases hoare_fwInnerJ (P := P) (base := base + 4 + 1 + 3 + 2 + 1) (a0 := a0) (m0 := m0)
                  hk hi hbm_le (by omega) hma_ge hma_le hmik_t hc_if.ifZero_else m_ld
                ⟨hmldB, by rw [hmld_eq _ (by omega) (by omega), hmN],
                  by rw [hmld_eq _ (by omega) (by omega), hmZ],
                  by rw [hmld_eq _ (by omega) (by omega), hm1],
                  by rw [hmld_eq _ (by omega) (by omega), hmb],
                  by rw [hmld_eq _ (by omega) (by omega), hI],
                  by rw [hmld_eq _ (by omega) (by omega), hIR],
                  by rw [hmld_eq _ (by omega) (by omega), hmJ],
                  by rw [hmld_eq _ (by omega) (by omega), hmJRem],
                  by rw [hmld_eq _ (by omega) (by omega), hT0],
                  by rw [hmld_eq _ (by omega) (by omega), hT1],
                  fun u v => by rw [hmld_eq _ (by omega) (by omega), hmat u v],
                  fun r hr => by rw [hmld_eq r (by rcases hr with h | h | h <;> omega) (by rcases hr with h | h | h <;> omega), hfr r hr]⟩ with
                ⟨m_br, t_br, ht_br, he_br, hmbrB, hmbrN, hmbrZ, hmbr1, hmbrb, hmbrI, hmbrIR, hmbrJ, hmbrJR, hmbrT0, hmbrT1, hmbrMat, hmbrFr⟩
              have hif1 := Exec.ifZero_false (B := valBound n) (m := m_ld) hc_if
                (by omega) (by omega) (by simp [fwInnerJ, Stmt.seqs, Stmt.len]; omega)
                (by simp [m_ld, hmik_t]) (hmldB _) hmbrZ he_br
              exact ⟨m_br, 1 + t_br + 1, by omega, hif1, hmbrB, hmbrN, hmbrZ, hmbr1, hmbrb,
                hmbrI, hmbrIR, hmbrJ, hmbrJR, hmbrT0, hmbrT1, hmbrMat, hmbrFr⟩
            · have hmik_f : fwPrefix a0 k ⟨i, hi⟩ ⟨k, hk⟩ = false := Bool.eq_false_iff.mpr hmik_t
              have hif1 := Exec.ifZero_true (B := valBound n) (m := m_ld) hc_if
                (by omega) (by simp [fwInnerJ, Stmt.seqs, Stmt.len]; omega)
                (by simp [m_ld, hmik_f]) Exec.nop
              refine ⟨m_ld, 1 + 0, by omega, hif1, hmldB,
                by rw [hmld_eq _ (by omega) (by omega), hmN],
                by rw [hmld_eq _ (by omega) (by omega), hmZ],
                by rw [hmld_eq _ (by omega) (by omega), hm1],
                by rw [hmld_eq _ (by omega) (by omega), hmb],
                by rw [hmld_eq _ (by omega) (by omega), hI],
                by rw [hmld_eq _ (by omega) (by omega), hIR],
                by rw [hmld_eq _ (by omega) (by omega), hmJ],
                by rw [hmld_eq _ (by omega) (by omega), hmJRem],
                by rw [hmld_eq _ (by omega) (by omega), hT0],
                by rw [hmld_eq _ (by omega) (by omega), hT1],
                fun u v => ?_,
                fun r hr => by rw [hmld_eq r (by rcases hr with h | h | h <;> omega) (by rcases hr with h | h | h <;> omega), hfr r hr]⟩
              rw [hmld_eq _ (by omega) (by omega), hmat u v]
              by_cases hui : u.val = i
              · have hu_eq : u = ⟨i, hi⟩ := Fin.ext hui
                rw [hu_eq]; simp [fwPrefix, hk, fwStep, hmik_f]
              · have hiff : u.val < i + 1 ↔ u.val < i := by omega
                simp only [hiff]
          rcases hbranch with ⟨m_br, t_br, ht_br, he_br, hmbrB, hmbrN, hmbrZ, hmbr1, hmbrb,
            hmbrI, hmbrIR, hmbrJ, hmbrJR, hmbrT0, hmbrT1, hmbrMat, hmbrFr⟩
          have e_add := Exec.add (P := P) (B := valBound n) (m := m_br)
            (by simpa [Nat.add_assoc, arrayLoad_len, ifNz_len] using hcI.seq_right.seq_right)
            (by omega) (by omega) (by omega) (hmbrB _) (hmbrB _)
          rw [hmbrT1, hmbrN, show matAddr + i * n + n = matAddr + (i + 1) * n by omega] at e_add
          have hseq := e_ld.seq (he_br.seq e_add)
          refine ⟨_, 2 + (t_br + 1), by omega, by simpa [Stmt.seqs, Stmt.len, Nat.add_assoc] using hseq,
            ⟨memB_update hmbrB (by omega), by simp [hmbrN],
              by simp [show baseMatReg ≠ rT1 by omega, hmbrb],
              by simp [hmbrI], by simp [hmbrIR], by simp [hmbrT0], by simp,
              fun u v => by rw [Function.update_of_ne (by omega)]; exact hmbrMat u v,
              fun r hr => by rw [Function.update_of_ne (by rcases hr with h | h | h <;> omega)]; exact hmbrFr r hr⟩,
            by simp [hmbrJ], by simp [hmbrJR], by simp [hmbrZ], by simp [hmbr1]⟩)
      rcases hforI (by simpa [Nat.add_assoc, mov_len, Stmt.seqs] using hc.seq_right.seq_left) m₁
        ⟨⟨memB_update hmB (by omega), by simp [m₁, hmN],
          by simp [m₁, show baseMatReg ≠ rT1 by omega, hmb],
          by simp [m₁, hmI], by simp [m₁, hmIRem], by simp [m₁, hT0], by simp [m₁],
          fun u v => by simp [m₁, show matAddr + u.val * n + v.val ≠ rT1 by omega, hmat u v],
          fun r hr => by simp [m₁, show r ≠ rT1 by rcases hr with h | h | h <;> omega, hfr r hr]⟩,
          by simp [m₁, hmN], by simp [m₁, hmZ], by simp [m₁, hm1]⟩ with
        ⟨m₂, t₂, ht₂, he₂, ⟨hm2B, hm2N, hm2b, hm2I, hm2IR, hm2T0, _, hm2Mat, hm2Fr⟩, _, _, hm2Z, hm21⟩
      have e_add0 := Exec.add (P := P) (B := valBound n) (m := m₂)
        (by simpa [Nat.add_assoc, mov_len, forRange_len] using hc.seq_right.seq_right)
        (by omega) (by omega) (by omega) (hm2B _) (hm2B _)
      rw [hm2T0, hm2N, show matAddr + k * n + n = matAddr + (k + 1) * n by omega] at e_add0
      have e_add0' : Exec P (base + 4 + 1 +
          (Stmt.forRange rZ r1 rJ rJRem rN
            (Stmt.seqs [.arrayLoad rT2 rT1 rI rT3, .ifNz rZ rT2 fwInnerJ .nop, .add rT1 rT1 rN])).len)
          1 (valBound n) m₂ (Function.update m₂ rT0 (matAddr + (k + 1) * n)) 1 := by
        simpa [forRange_len, Stmt.seqs, Nat.add_assoc] using e_add0
      have e_mov' : Exec P (base + 4) 1 (valBound n) m m₁ 1 := by
        simpa [Nat.add_assoc] using e_mov
      have hseq := e_mov'.seq (he₂.seq e_add0')
      refine ⟨_, 1 + (t₂ + 1), ?_, by simpa [Stmt.seqs, Stmt.len, Nat.add_assoc] using hseq,
        ⟨memB_update hm2B (by omega), by simp [hm2N],
          by simp [show baseMatReg ≠ rT0 by omega, hm2b], by simp,
          fun u v => by
            rw [Function.update_of_ne (by omega), hm2Mat u v]
            simp [u.isLt],
          fun r hr => by rw [Function.update_of_ne (by rcases hr with h | h | h <;> omega)]; exact hm2Fr r hr⟩,
        by simp [hm2I], by simp [hm2IR], by simp [hm2Z], by simp [hm21]⟩
      have : n * (12 * n + 14 + 4) = 12 * n * n + 18 * n := by ring
      omega)
  have hforK' : Hoare P (base + 1) (valBound n)
      (.forRange rZ r1 rI rIRem rN
        (.seqs [.mov rZ rT1 baseMatReg,
          .forRange rZ r1 rJ rJRem rN
            (.seqs [.arrayLoad rT2 rT1 rI rT3, .ifNz rZ rT2 fwInnerJ .nop, .add rT1 rT1 rN]),
          .add rT0 rT0 rN]))
      (fun m => MemB n m ∧ m rN = n ∧ m rZ = 0 ∧ m r1 = 1 ∧ m baseMatReg = matAddr ∧
        m rT0 = matAddr ∧
        (∀ i j : Fin n, m (matAddr + i.val * n + j.val) = if fwPrefix a0 0 i j then 1 else 0) ∧
        Frame m)
      (fun m => MemB n m ∧ m rN = n ∧ m rZ = 0 ∧ m r1 = 1 ∧ m baseMatReg = matAddr ∧
        (∀ i j : Fin n, m (matAddr + i.val * n + j.val) = if boolClosure a0 i j then 1 else 0) ∧
        Frame m)
      (12 * n * n * n + 20 * n * n + 20 * n + 9) :=
    hforK.weaken
      (fun m ⟨hmB, hmN, hmZ, hm1, hmb, hT0, hmat, hfr⟩ =>
        ⟨⟨hmB, hmN, hmb, by simpa using hT0, hmat, hfr⟩, hmN, hmZ, hm1⟩)
      (fun m ⟨⟨hmB, hmN, hmb, _, hmat, hfr⟩, _, _, hmZ, hm1⟩ =>
        ⟨hmB, hmN, hmZ, hm1, hmb, fun i j => by rw [boolClosure_eq_fwPrefix]; exact hmat i j, hfr⟩)
      (by
        have h1 : n * (12 * n * n + 18 * n + 10 + 4) = 12 * n * n * n + 18 * n * n + 14 * n := by ring
        have h2 : 18 * n * n ≤ 20 * n * n := Nat.mul_le_mul_right n (Nat.mul_le_mul_right n (by omega))
        omega)
  have hseq := hmov.seq hforK'
  change Hoare P base (valBound n)
    ((Stmt.mov rZ rT0 baseMatReg).seq
      (.forRange rZ r1 rI rIRem rN
        (.seqs [.mov rZ rT1 baseMatReg,
          .forRange rZ r1 rJ rJRem rN
            (.seqs [.arrayLoad rT2 rT1 rI rT3, .ifNz rZ rT2 fwInnerJ .nop, .add rT1 rT1 rN]),
          .add rT0 rT0 rN]))) _ _ _
  exact hseq.weaken
    (fun m ⟨hmB, hmN, hmZ, hm1, hmb, hmat, h0⟩ =>
      ⟨hmB, hmN, hmZ, hm1, hmb, hmat, fun r _ => h0 r⟩)
    (fun _ h => h)
    (by omega)

/-! ## Section 3: `(n + 1)`-ary Trie + Linked List Invariant and `progTrieUpsert` -/

/-- Encode a `DPState n` as a key of length `2 * n + 1` with entries in `{0 .. n}`. -/
noncomputable def stateKey {n : ℕ} (s : DPState n) (d : ℕ) : ℕ :=
  if h1 : d < n then
    if (⟨d, h1⟩ : Fin n) ∈ s.1 then 1 else 0
  else if h2 : d < 2 * n then
    (s.2 (some ⟨d - n, by omega⟩)).val
  else if d = 2 * n then
    (s.2 none).val
  else 0

lemma stateKey_le {n : ℕ} (s : DPState n) (d : ℕ) : stateKey s d ≤ n := by
  unfold stateKey
  split_ifs with h1 h2 h3 h4
  · omega
  · omega
  · exact Nat.lt_succ_iff.mp (s.2 _).isLt
  · exact Nat.lt_succ_iff.mp (s.2 _).isLt
  · omega

lemma stateKey_inj {n : ℕ} {s₁ s₂ : DPState n}
    (h : ∀ d < 2 * n + 1, stateKey s₁ d = stateKey s₂ d) : s₁ = s₂ := by
  apply Prod.ext
  · ext x
    have hx := h x.val (by omega)
    unfold stateKey at hx
    simp only [x.isLt, ↓reduceDIte, Fin.eta] at hx
    by_cases h1 : x ∈ s₁.1 <;> by_cases h2 : x ∈ s₂.1 <;> simp [h1, h2] at hx ⊢
  · funext c
    cases c with
    | none =>
      have hc := h (2 * n) (by omega)
      unfold stateKey at hc
      have h1 : ¬ (2 * n < n) := by omega
      have h2 : ¬ (2 * n < 2 * n) := by omega
      simp only [h1, h2, ↓reduceDIte, ↓reduceIte] at hc
      exact Fin.ext hc
    | some y =>
      have hc := h (n + y.val) (by omega)
      unfold stateKey at hc
      have h1 : ¬ (n + y.val < n) := by omega
      have h2 : n + y.val < 2 * n := by omega
      simp only [h1, h2, ↓reduceDIte] at hc
      have hy : (⟨n + y.val - n, by omega⟩ : Fin n) = y := Fin.ext (by dsimp; omega)
      rw [hy] at hc
      exact Fin.ext hc

/-- Walk `d` levels in the trie starting from `root` along key `k`. Returns `0` if any link is `0`. -/
def trieWalk (m : ℕ → ℕ) (root : ℕ) (k : ℕ → ℕ) : ℕ → ℕ
  | 0 => root
  | d + 1 =>
    let p := trieWalk m root k d
    if p = 0 then 0 else m (p + k d)

/-- Pointer-following along a linked list of length `l`. -/
def listWalk (m : ℕ → ℕ) : ℕ → ℕ → ℕ
  | p, 0 => p
  | p, l + 1 => listWalk m (m p) l

/-- Combined invariant for a layer's linked list + `(n + 1)`-ary trie in the bump heap
    `[heapStart, m rHeap)`. -/
structure TrieListInv (n heapStart slack : ℕ) (tbl : DPState n → ℕ) (keys : List (DPState n))
    (addrOf : DPState n → ℕ) (nodes : Finset ℕ) (nodeDepth : ℕ → ℕ) (m : ℕ → ℕ) : Prop where
  heapStart_ge : heapBase n ≤ heapStart
  heap_ge      : heapStart + (n + 1) ≤ m rHeap
  heap_le      : m rHeap ≤ heapStart + (n + 1) + keys.length * (2 * n * (n + 1) + (2 * n + 3)) + slack
  keys_nodup   : keys.Nodup
  keys_iff     : ∀ s, s ∈ keys ↔ 0 < tbl s
  root_mem     : m rTrieRoot ∈ nodes
  root_depth   : nodeDepth (m rTrieRoot) = 0
  -- All trie nodes lie in `[heapStart, m rHeap)` and are pairwise disjoint of size `n + 1`
  nodes_bounds : ∀ p ∈ nodes, heapStart ≤ p ∧ p + (n + 1) ≤ m rHeap ∧ nodeDepth p ≤ 2 * n
  nodes_disj   : ∀ p₁ ∈ nodes, ∀ p₂ ∈ nodes, p₁ ≠ p₂ → p₁ + (n + 1) ≤ p₂ ∨ p₂ + (n + 1) ≤ p₁
  -- All list records lie in `[heapStart, m rHeap)`, pairwise disjoint of size `2 * n + 3`, and disjoint from trie nodes
  rec_bounds   : ∀ s ∈ keys, heapStart ≤ addrOf s ∧ addrOf s + (2 * n + 3) ≤ m rHeap
  rec_disj     : ∀ s₁ ∈ keys, ∀ s₂ ∈ keys, s₁ ≠ s₂ →
    addrOf s₁ + (2 * n + 3) ≤ addrOf s₂ ∨ addrOf s₂ + (2 * n + 3) ≤ addrOf s₁
  rec_node_disj : ∀ s ∈ keys, ∀ p ∈ nodes,
    addrOf s + (2 * n + 3) ≤ p ∨ p + (n + 1) ≤ addrOf s
  -- Linked list structure
  list_head    : match keys with
    | [] => m rNxtHead = 0
    | s :: _ => m rNxtHead = addrOf s
  list_links   : ∀ idx (h : idx < keys.length),
    m (addrOf keys[idx]) = if h2 : idx + 1 < keys.length then addrOf keys[idx + 1] else 0
  rec_weight   : ∀ s ∈ keys, m (addrOf s + 1) = tbl s
  rec_key      : ∀ s ∈ keys, ∀ d < 2 * n + 1, m (addrOf s + 2 + d) = stateKey s d
  -- Trie tree structure
  trie_child   : ∀ p ∈ nodes, nodeDepth p < 2 * n → ∀ c ≤ n,
    m (p + c) = 0 ∨ (m (p + c) ∈ nodes ∧ nodeDepth (m (p + c)) = nodeDepth p + 1)
  trie_inj     : ∀ p₁ ∈ nodes, ∀ p₂ ∈ nodes, nodeDepth p₁ < 2 * n → nodeDepth p₂ < 2 * n →
    ∀ c₁ ≤ n, ∀ c₂ ≤ n, m (p₁ + c₁) ≠ 0 → m (p₁ + c₁) = m (p₂ + c₂) → p₁ = p₂ ∧ c₁ = c₂
  trie_leaf    : ∀ s : DPState n,
    trieWalk m (m rTrieRoot) (stateKey s) (2 * n + 1) = if s ∈ keys then addrOf s else 0

lemma trieWalk_step_mem {n heapStart slack : ℕ} {tbl : DPState n → ℕ} {keys : List (DPState n)}
    {addrOf : DPState n → ℕ} {nodes : Finset ℕ} {nodeDepth : ℕ → ℕ} {m : ℕ → ℕ}
    (hTL : TrieListInv n heapStart slack tbl keys addrOf nodes nodeDepth m)
    (k : ℕ → ℕ) (hk : ∀ d < 2 * n, k d ≤ n) :
    ∀ d ≤ 2 * n,
      trieWalk m (m rTrieRoot) k d = 0 ∨
      (trieWalk m (m rTrieRoot) k d ∈ nodes ∧ nodeDepth (trieWalk m (m rTrieRoot) k d) = d) := by
  intro d
  induction d with
  | zero => intro _; exact Or.inr ⟨hTL.root_mem, hTL.root_depth⟩
  | succ d ih =>
    intro hd
    simp only [trieWalk]
    rcases ih (by omega) with h0 | ⟨hp, hdep⟩
    · left; simp [h0]
    · have hp_ne : trieWalk m (m rTrieRoot) k d ≠ 0 := by
        have := (hTL.nodes_bounds _ hp).1; have := hTL.heapStart_ge; have := heapBase_ge n; omega
      simp only [hp_ne, ↓reduceIte]
      rcases hTL.trie_child _ hp (by omega) (k d) (hk d (by omega)) with hc0 | ⟨hcm, hcd⟩
      · exact Or.inl hc0
      · exact Or.inr ⟨hcm, by omega⟩

lemma trieWalk_inj {n heapStart slack : ℕ} {tbl : DPState n → ℕ} {keys : List (DPState n)}
    {addrOf : DPState n → ℕ} {nodes : Finset ℕ} {nodeDepth : ℕ → ℕ} {m : ℕ → ℕ}
    (hTL : TrieListInv n heapStart slack tbl keys addrOf nodes nodeDepth m)
    (k₁ k₂ : ℕ → ℕ) (hk₁ : ∀ d < 2 * n, k₁ d ≤ n) (hk₂ : ∀ d < 2 * n, k₂ d ≤ n) :
    ∀ d ≤ 2 * n,
      trieWalk m (m rTrieRoot) k₁ d ≠ 0 →
      trieWalk m (m rTrieRoot) k₁ d = trieWalk m (m rTrieRoot) k₂ d →
      ∀ j < d, k₁ j = k₂ j := by
  intro d
  induction d with
  | zero => intro _ _ _ j hj; omega
  | succ d ih =>
    intro hd hne heq j hj
    simp only [trieWalk] at hne heq
    have hp1 : trieWalk m (m rTrieRoot) k₁ d ≠ 0 := by
      intro h0; simp [h0] at hne
    have hp2 : trieWalk m (m rTrieRoot) k₂ d ≠ 0 := by
      intro h0
      rw [h0] at heq
      simp only [hp1, ↓reduceIte] at heq
      exact hne (by simp [hp1, heq])
    simp only [hp1, hp2, ↓reduceIte] at hne heq
    rcases trieWalk_step_mem hTL k₁ hk₁ d (by omega) with h0 | ⟨hm1, hd1⟩
    · exact absurd h0 hp1
    rcases trieWalk_step_mem hTL k₂ hk₂ d (by omega) with h0 | ⟨hm2, hd2⟩
    · exact absurd h0 hp2
    rcases hTL.trie_inj _ hm1 _ hm2 (by omega) (by omega) (k₁ d) (hk₁ d (by omega))
        (k₂ d) (hk₂ d (by omega)) hne heq with ⟨hpeq, hkeq⟩
    by_cases hjd : j = d
    · subst hjd; exact hkeq
    · exact ih (by omega) hp1 hpeq j (by omega)

lemma trieWalk_congr {m₁ m₂ : ℕ → ℕ} {root : ℕ} {k : ℕ → ℕ} :
    ∀ d, (∀ j < d, trieWalk m₁ root k j ≠ 0 → m₂ (trieWalk m₁ root k j + k j) = m₁ (trieWalk m₁ root k j + k j)) →
      trieWalk m₂ root k d = trieWalk m₁ root k d := by
  intro d
  induction d with
  | zero => intro _; rfl
  | succ d ih =>
    intro h
    have hprev := ih (fun j hj => h j (by omega))
    simp only [trieWalk, hprev]
    split_ifs with h0
    · rfl
    · exact h d (by omega) h0

end DeadlineDPRAM


