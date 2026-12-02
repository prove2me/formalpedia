-- Prove2me | Definitions.hex_01.hex_48.Def_CountingLinExt33_DeadlineDPRAMCoreSteps
-- name    : CountingLinExt33_DeadlineDPRAMCoreSteps
-- status  : Definition
-- author  : @ogiekako
-- created : 2026-12-01T14:12:43.958155+00:00
-- url     : https://prove2.me/theorems/01481985-b5ca-598f-be95-036a53339e80
-- title:
--   Core DFS transition step RAM Hoare proofs for deadline DP
-- statement:
--   Proves Hoare triples for the main compatible-pattern transition steps and successor-weight accumulation in the weighted deadline DP RAM implementation.
-- source:
--   STOC 2027 submission #725, Counting Linear Extensions Faster than 2^n, Sections 3-5

import Mathlib
import Definitions.hex_e6.hex_66.Def_CountingLinExt33_RAMLib
import Definitions.hex_37.hex_31.Def_CountingLinExt33_DeadlineDPAlgo
import Definitions.hex_23.hex_0a.Def_CountingLinExt33_DeadlineDPRAM
import Definitions.hex_f5.hex_63.Def_CountingLinExt33_DeadlineDPRAMCore
import Definitions.hex_f1.hex_46.Def_CountingLinExt33_DeadlineDPRAMTrie
import Definitions.hex_08.hex_a2.Def_CountingLinExt33_DeadlineDPRAMAug
import Definitions.hex_f4.hex_5a.Def_CountingLinExt33_DeadlineDPRAMSteps

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-!
# Core Transition Hoare Proofs (`DeadlineDPRAMCoreSteps`)

Proves Hoare triples for `progCoreSteps` (`hoare_coreSteps`), factored into:
1. `hoare_coreIdealCheck`
2. `hoare_coreUpperCheck`
3. `hoare_coreRelInnerZ`
4. `hoare_coreRelLoop`
5. `hoare_coreSteps`
-/

namespace DeadlineDPRAM

open MinrankTW CountingLinExt33 CountingLinExt33.Main RAMLib DeadlineDP
open scoped Classical BigOperators

/-! ## Section 1: Pure Core-Transition Helpers -/

/-- Number of newly released elements of `B` with pattern value `c` when adding `x` to `I`,
    restricted to `v.val < k`. -/
noncomputable def newlyRelPrefix {n : ℕ} (R : Fin n → Fin n → Bool) (B : Finset (Fin n))
    (g : Fin n → Option (Fin n)) (I : Finset (Fin n)) (x : Fin n) (k : ℕ) (c : Option (Fin n)) : ℕ :=
  (B.filter (fun v => v.val < k ∧ g v = c ∧ R x v = true ∧
    ∀ z : Fin n, z ∉ B → R z v = true → z = x ∨ z ∈ I)).card

lemma newlyRelPrefix_zero {n : ℕ} (R : Fin n → Fin n → Bool) (B : Finset (Fin n))
    (g : Fin n → Option (Fin n)) (I : Finset (Fin n)) (x : Fin n) (c : Option (Fin n)) :
    newlyRelPrefix R B g I x 0 c = 0 := by
  simp [newlyRelPrefix]

lemma newlyRelPrefix_succ {n : ℕ} (R : Fin n → Fin n → Bool) (B : Finset (Fin n))
    (g : Fin n → Option (Fin n)) (I : Finset (Fin n)) (x : Fin n) {k : ℕ} (hk : k < n) (c : Option (Fin n)) :
    newlyRelPrefix R B g I x (k + 1) c =
      newlyRelPrefix R B g I x k c +
        if (⟨k, hk⟩ : Fin n) ∈ B ∧ g ⟨k, hk⟩ = c ∧ R x ⟨k, hk⟩ = true ∧
            ∀ z : Fin n, z ∉ B → R z ⟨k, hk⟩ = true → z = x ∨ z ∈ I then 1 else 0 := by
  unfold newlyRelPrefix
  let vf : Fin n := ⟨k, hk⟩
  let S := B.filter (fun v => v.val < k ∧ g v = c ∧ R x v = true ∧
    ∀ z : Fin n, z ∉ B → R z v = true → z = x ∨ z ∈ I)
  let S' := B.filter (fun v => v.val < k + 1 ∧ g v = c ∧ R x v = true ∧
    ∀ z : Fin n, z ∉ B → R z v = true → z = x ∨ z ∈ I)
  have hnot : vf ∉ S := by simp [S, vf]
  by_cases hcond : vf ∈ B ∧ g vf = c ∧ R x vf = true ∧
      ∀ z : Fin n, z ∉ B → R z vf = true → z = x ∨ z ∈ I
  · have heq : S' = insert vf S := by
      ext v
      simp only [S', S, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hvB, hlt, hgv, hxv, hall⟩
        by_cases hvk : v.val < k
        · exact Or.inr ⟨hvB, hvk, hgv, hxv, hall⟩
        · exact Or.inl (Fin.ext (by dsimp [vf]; omega))
      · rintro (rfl | ⟨hvB, hlt, hgv, hxv, hall⟩)
        · exact ⟨hcond.1, by dsimp [vf]; omega, hcond.2.1, hcond.2.2.1, hcond.2.2.2⟩
        · exact ⟨hvB, by omega, hgv, hxv, hall⟩
    rw [show (B.filter _) = S' from rfl, heq, Finset.card_insert_of_notMem hnot, if_pos hcond]
  · have heq : S' = S := by
      ext v
      simp only [S', S, Finset.mem_filter]
      constructor
      · rintro ⟨hvB, hlt, hgv, hxv, hall⟩
        have hvk : v.val < k := by
          by_contra hge
          have hv_eq : v = vf := Fin.ext (by dsimp [vf]; omega)
          subst hv_eq; exact hcond ⟨hvB, hgv, hxv, hall⟩
        exact ⟨hvB, hvk, hgv, hxv, hall⟩
      · rintro ⟨hvB, hlt, hgv, hxv, hall⟩
        exact ⟨hvB, by omega, hgv, hxv, hall⟩
    rw [show (B.filter _) = S' from rfl, heq, if_neg hcond, Nat.add_zero]

lemma newlyRelPrefix_full {n : ℕ} {P : PartialOrder (Fin n)} {R : Fin n → Fin n → Bool}
    (hR : ∀ i j, R i j = true ↔ P.lt i j) (B : Finset (Fin n))
    (g : Fin n → Option (Fin n)) (I : Finset (Fin n)) (x : Fin n) (c : Option (Fin n)) :
    newlyRelPrefix R B g I x n c =
      (B.filter (fun v => g v = c ∧ P.lt x v ∧
        ∀ z : Fin n, z ∉ B → P.lt z v → z = x ∨ z ∈ I)).card := by
  unfold newlyRelPrefix
  congr 1; ext v
  simp only [Finset.mem_filter, Fin.isLt, true_and, hR]

lemma coreTarget_q_lt {n : ℕ} {P : PartialOrder (Fin n)} {R : Fin n → Fin n → Bool}
    (hR : ∀ i j, R i j = true ↔ P.lt i j) {B : Finset (Fin n)}
    {g : Fin n → Option (Fin n)} {s : DPState n} {x : Fin n}
    (hxB : x ∉ B) (hxI : x ∉ s.1)
    (hs_q : ∀ c, (s.2 c).val ≤ released P B g s.1 c) (c : Option (Fin n)) :
    (s.2 c).val + newlyRelPrefix R B g s.1 x n c < n + 1 := by
  rw [newlyRelPrefix_full hR]
  have h1 := hs_q c
  have h2 := released_insert_eq P B g s.1 x hxB hxI c
  have h3 : released P B g (insert x s.1) c ≤ B.card := Finset.card_filter_le _ _
  have h4 : B.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ B
  omega

/-- Unique target of `CoreStep P B g hg x s` when `hs_q` holds. -/
noncomputable def coreTarget {n : ℕ} {P : PartialOrder (Fin n)} {R : Fin n → Fin n → Bool}
    (hR : ∀ i j, R i j = true ↔ P.lt i j) {B : Finset (Fin n)}
    {g : Fin n → Option (Fin n)} {s : DPState n} {x : Fin n}
    (hxB : x ∉ B) (hxI : x ∉ s.1)
    (hs_q : ∀ c, (s.2 c).val ≤ released P B g s.1 c) : DPState n :=
  (insert x s.1, fun c => ⟨(s.2 c).val + newlyRelPrefix R B g s.1 x n c,
    coreTarget_q_lt hR hxB hxI hs_q c⟩)

/-- Partial core transition sum for `x.val < k`. -/
noncomputable def coreSumPrefix {n : ℕ} (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (g : Fin n → Option (Fin n)) (hg : Compatible P B g) (s : DPState n) (k : ℕ) (t : DPState n) : ℕ :=
  ∑ x : Fin n, if x.val < k ∧ CoreStep P B g hg x s t then 1 else 0

lemma coreSumPrefix_zero {n : ℕ} (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (g : Fin n → Option (Fin n)) (hg : Compatible P B g) (s t : DPState n) :
    coreSumPrefix P B g hg s 0 t = 0 := by
  simp [coreSumPrefix]

lemma coreSumPrefix_full {n : ℕ} (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (g : Fin n → Option (Fin n)) (hg : Compatible P B g) (s t : DPState n) :
    coreSumPrefix P B g hg s n t = ∑ x : Fin n, if CoreStep P B g hg x s t then 1 else 0 := by
  unfold coreSumPrefix
  congr 1; ext x; simp [x.isLt]

lemma coreSumPrefix_succ {n : ℕ} (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (g : Fin n → Option (Fin n)) (hg : Compatible P B g) (s : DPState n) {k : ℕ} (hk : k < n) (t : DPState n) :
    coreSumPrefix P B g hg s (k + 1) t =
      coreSumPrefix P B g hg s k t + if CoreStep P B g hg ⟨k, hk⟩ s t then 1 else 0 := by
  unfold coreSumPrefix
  let xf : Fin n := ⟨k, hk⟩
  have hsplit : ∀ x : Fin n, (if x.val < k + 1 ∧ CoreStep P B g hg x s t then (1 : ℕ) else 0) =
      (if x.val < k ∧ CoreStep P B g hg x s t then 1 else 0) +
      (if x = xf ∧ CoreStep P B g hg xf s t then 1 else 0) := by
    intro x
    by_cases hxeq : x = xf
    · subst hxeq; simp [xf]
    · have hne : x.val ≠ k := fun h => hxeq (Fin.ext h)
      have hiff : (x.val < k + 1 ∧ CoreStep P B g hg x s t) ↔ (x.val < k ∧ CoreStep P B g hg x s t) := by
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
      rw [if_congr hiff rfl rfl]; simp [hxeq]
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single xf]
  · simp [xf]
  · intro x _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ xf) h

/-! ## Section 2: Sub-statements and Lengths -/

private def coreIdealCheckStmt : Stmt :=
  .seqs [
    .const rT6 1,
    .mov rZ rT7 rBaseQ,
    .forRange rZ r1 rL0 rL0Rem rN
      (.seqs [
        .arrayLoad rT8 rBaseB rL0 rT9,
        .ifZero rZ rT8
          (.seqs [
            .arrayLoad rT8 rT7 rI rT9,
            .ifNz rZ rT8
              (.seqs [
                .arrayLoad rT8 rStateKey rL0 rT9,
                .ifZero rZ rT8 (.const rT6 0) .nop
              ])
              .nop
          ])
          .nop,
        .add rT7 rT7 rN
      ])
  ]

private lemma coreIdealCheckStmt_len : coreIdealCheckStmt.len = 22 := by decide

private def coreUpperCheckStmt : Stmt :=
  .ifNz rZ rT6
    (.seqs [
      .add rT8 rStateKey rN,
      .arrayLoad rT8 rT8 rI rT9,
      .ifNz rZ rT8
        (.seqs [
          .mov rZ rT7 rBaseR,
          .forRange rZ r1 rL0 rL0Rem rN
            (.seqs [
              .arrayLoad rT8 rBaseB rL0 rT9,
              .ifNz rZ rT8
                (.seqs [
                  .arrayLoad rT8 rT7 rI rT9,
                  .ifNz rZ rT8 (.const rT6 0) .nop
                ])
                .nop,
              .add rT7 rT7 rN
            ])
        ])
        .nop
    ])
    .nop

private lemma coreUpperCheckStmt_len : coreUpperCheckStmt.len = 24 := by decide

private def coreRelInnerZStmt : Stmt :=
  .seqs [
    .const rT10 1,
    .mov rZ rT11 rBaseR,
    .forRange rZ r1 rL1 rL1Rem rN
      (.seqs [
        .arrayLoad rT12 rBaseB rL1 rT13,
        .ifZero rZ rT12
          (.seqs [
            .arrayLoad rT12 rT11 rL0 rT13,
            .ifNz rZ rT12
              (.seqs [
                .arrayLoad rT12 rStateKey rL1 rT13,
                .ifZero rZ rT12
                  (.seqs [
                    stmtEq rT12 rL1 rI rT8 rT13,
                    .ifZero rZ rT12 (.const rT10 0) .nop
                  ])
                  .nop
              ])
              .nop
          ])
          .nop,
        .add rT11 rT11 rN
      ])
  ]

private lemma coreRelInnerZStmt_len : coreRelInnerZStmt.len = 32 := by decide

private def coreRelLoopStmt : Stmt :=
  .forRange rZ r1 rL0 rL0Rem rN
    (.seqs [
      .arrayLoad rT8 rBaseB rL0 rT9,
      .ifNz rZ rT8
        (.seqs [
          .arrayLoad rT8 rT7 rL0 rT9,
          .ifNz rZ rT8
            (.seqs [
              coreRelInnerZStmt,
              .ifNz rZ rT10
                (.seqs [
                  .arrayLoad rT11 rBaseG rL0 rT12,
                  .add rT12 rBaseKey rN,
                  .add rT12 rT12 rT11,
                  .load rT13 rT12,
                  .inc r1 rT13,
                  .store rT12 rT13
                ])
                .nop
            ])
            .nop
        ])
        .nop
    ])

private lemma coreRelLoopStmt_len : coreRelLoopStmt.len = 55 := by decide

/-! ## Section 3: Hoare Lemmas for the 4 Sub-statements -/

/-- Check `IdealOn` for inserting `x` (`rI = x.val`): sets `rT6 := 1` iff
    `∀ y ∉ B, Q[y, x] = true → y ∈ s.1`. -/
private lemma hoare_coreIdealCheck {P : List Instr} {base n : ℕ}
    {R : Fin n → Fin n → Bool} {B : Finset (Fin n)} {Q : Fin n → Fin n → Bool}
    {s : DPState n} {x : Fin n} {stateAddr : ℕ} {m0 : ℕ → ℕ}
    (hbl : base + 30 ≤ valBound n)
    (hsa_ge : 64 ≤ stateAddr) (hsa_le : stateAddr + (2 * n + 1) ≤ valBound n) :
    Hoare P base (valBound n) coreIdealCheckStmt
      (fun m => StaticInv n R B m ∧ QMatEnc Q m ∧ m rI = x.val ∧ m rStateKey = stateAddr ∧
        (∀ l < 2 * n + 1, m (stateAddr + l) = stateKey s l) ∧ ∀ a, m a = m0 a)
      (fun m => StaticInv n R B m ∧ QMatEnc Q m ∧
        m rT6 = (if ∀ y : Fin n, y ∉ B → Q y x = true → y ∈ s.1 then 1 else 0) ∧
        (∀ a, a ≠ rL0 → a ≠ rL0Rem → a ≠ rT6 → a ≠ rT7 → a ≠ rT8 → a ≠ rT9 → m a = m0 a))
      (16 * n + 10) := by
  have hB1000 := valBound_ge_1000 n
  have hrN : rN = 0 := rfl; have hrZ : rZ = 1 := rfl; have hr1 : r1 = 2 := rfl
  have hrBB : rBaseB = 9 := rfl; have hrBQ : rBaseQ = 14 := rfl; have hrSK : rStateKey = 27 := rfl
  have hrI : rI = 30 := rfl; have hrT6 : rT6 = 42 := rfl; have hrT7 : rT7 = 43 := rfl
  have hrT8 : rT8 = 44 := rfl; have hrT9 : rT9 = 45 := rfl
  have hrL0 : rL0 = 50 := rfl; have hrL0Rem : rL0Rem = 51 := rfl; have hr2N : r2N = 54 := rfl
  have hn_le : n ≤ valBound n := by have := valBound_ge_heapBase n; unfold heapBase at this; omega
  have hq_ge : 64 ≤ baseQ n := by unfold baseQ; omega
  have hq_le : baseQ n + n * n ≤ valBound n := baseQ_add_nn_le n
  have hbb_ge : 64 ≤ baseB n := by unfold baseB; omega
  intro hc m ⟨hSt, hQ, hmI, hmSK, hsk, hm0⟩
  simp only [coreIdealCheckStmt, Stmt.seqs] at hc
  have e1 := Exec.const (P := P) (B := valBound n) (m := m) hc.seq_left (by omega) (by omega)
  let m1 := Function.update m rT6 1
  have hm1B : MemB n m1 := memB_update hSt.memB (by omega)
  have e2 := Exec.mov (P := P) (B := valBound n) (m := m1) hc.seq_right.seq_left
    (by omega) (by omega) (by omega) (by simp [m1, hSt.rZ_eq]) (by simp [m1, hSt.rBQ_eq]; omega)
  rw [show m1 rBaseQ = baseQ n by simp [m1, hSt.rBQ_eq]] at e2
  let m2 := Function.update m1 rT7 (baseQ n)
  have hm2B : MemB n m2 := memB_update hm1B (by omega)
  have hfor := Hoare.forRange (P := P) (base := base + 1 + 1) (rZ := rZ) (r1 := r1)
    (idx := rL0) (rem := rL0Rem) (lim := rN) (B := valBound n) (N := n) (stepCap := 12)
    (body := .seqs [
      .arrayLoad rT8 rBaseB rL0 rT9,
      .ifZero rZ rT8
        (.seqs [
          .arrayLoad rT8 rT7 rI rT9,
          .ifNz rZ rT8
            (.seqs [
              .arrayLoad rT8 rStateKey rL0 rT9,
              .ifZero rZ rT8 (.const rT6 0) .nop
            ])
            .nop
        ])
        .nop,
      .add rT7 rT7 rN
    ])
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hn_le
    (by simp [Stmt.seqs, Stmt.len]; omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Inv := fun k m => MemB n m ∧ m rT7 = baseQ n + k * n ∧
      m rT6 = (if ∀ y : Fin n, y.val < k → y ∉ B → Q y x = true → y ∈ s.1 then 1 else 0) ∧
      (∀ a, a ≠ rL0 → a ≠ rL0Rem → a ≠ rT6 → a ≠ rT7 → a ≠ rT8 → a ≠ rT9 → m a = m0 a))
    (hInv_init := fun m ⟨hmB, h7, h6, hfr⟩ _ _ _ =>
      ⟨memB_update (memB_update hmB (by omega)) hn_le, by simp [h7], by simp [h6],
       fun a h1 h2 h3 h4 h5 h6 => by rw [Function.update_of_ne h2, Function.update_of_ne h1, hfr a h1 h2 h3 h4 h5 h6]⟩)
    (hInv_step := fun k hk m ⟨hmB, h7, h6, hfr⟩ _ _ _ _ =>
      ⟨memB_update (memB_update hmB (by omega)) (by omega), by simp [h7], by simp [h6],
       fun a h1 h2 h3 h4 h5 h6 => by rw [Function.update_of_ne h2, Function.update_of_ne h1, hfr a h1 h2 h3 h4 h5 h6]⟩)
    (hbody := fun y hy hcb m ⟨⟨hmB, h7, h6, hfr⟩, hmL0, hmL0R, hmZ, hm1⟩ => by
      simp only [Stmt.seqs] at hcb
      let yf : Fin n := ⟨y, hy⟩
      have hbb_le : baseB n + y ≤ valBound n := by have := baseB_add_n_le n; omega
      have hy_mul : (y + 1) * n = y * n + n := by ring
      have hy_next_le : baseQ n + (y + 1) * n ≤ valBound n := by
        have : (y + 1) * n ≤ n * n := Nat.mul_le_mul_right n (by omega); omega
      have hfr_m : ∀ a, a ≠ rL0 → a ≠ rL0Rem → a ≠ rT6 → a ≠ rT7 → a ≠ rT8 → a ≠ rT9 → m a = m0 a := hfr
      have hmN : m rN = n := by rw [hfr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), ← hm0, hSt.rN_eq]
      have hmBB : m rBaseB = baseB n := by rw [hfr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), ← hm0, hSt.rBB_eq]
      have hmI' : m rI = x.val := by rw [hfr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), ← hm0, hmI]
      have hmSK' : m rStateKey = stateAddr := by rw [hfr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), ← hm0, hmSK]
      -- 1. load B[y]
      have eb1 := Exec.arrayLoad (P := P) (B := valBound n) (m := m) hcb.seq_left
        (by omega) (by omega) (by omega) (by omega) (by rw [hmBB]; have := baseB_add_n_le n; omega)
        (by rw [hmL0]; omega) (by rw [hmBB, hmL0]; exact hbb_le) (hmB _) (by rw [hmBB, hmL0]; omega)
      rw [hmBB, hmL0, hfr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), ← hm0, hSt.B_ind yf] at eb1
      let mb1 := Function.update (Function.update m rT9 (baseB n + y)) rT8 (if yf ∈ B then 1 else 0)
      have hmb1B : MemB n mb1 := memB_update (memB_update hmB hbb_le) (by split_ifs <;> omega)
      have hmb1_eq : ∀ a, a ≠ rT8 → a ≠ rT9 → mb1 a = m a := fun a h1 h2 => by
        dsimp only [mb1]; rw [Function.update_of_ne h1, Function.update_of_ne h2]
      -- Compute branch result (m_br, t_br)
      have hbr : ∃ m_br t_br, t_br ≤ 9 ∧
          Exec P (base + 1 + 1 + 3 + 2)
            (Stmt.ifZero rZ rT8
              ((Stmt.arrayLoad rT8 rT7 rI rT9).seq
                (Stmt.ifNz rZ rT8
                  ((Stmt.arrayLoad rT8 rStateKey rL0 rT9).seq (Stmt.ifZero rZ rT8 (Stmt.const rT6 0) Stmt.nop))
                  Stmt.nop))
              Stmt.nop).len (valBound n) mb1 m_br t_br ∧
          MemB n m_br ∧
          m_br rT6 = (if ∀ u : Fin n, u.val < y + 1 → u ∉ B → Q u x = true → u ∈ s.1 then 1 else 0) ∧
          (∀ a, a ≠ rT6 → a ≠ rT8 → a ≠ rT9 → m_br a = m a) := by
        have hc_if1 := hcb.seq_right.seq_left
        by_cases hyB : yf ∈ B
        · have hif1 := Exec.ifZero_false (B := valBound n) (m := mb1) (m' := mb1) hc_if1
            (by omega) (by omega) (by simp [Stmt.len]; omega) (by simp [mb1, hyB]) (hmb1B _)
            (by rw [hmb1_eq _ (by omega) (by omega), hmZ]) Exec.nop
          have hiff : (∀ u : Fin n, u.val < y + 1 → u ∉ B → Q u x = true → u ∈ s.1) ↔
                      (∀ u : Fin n, u.val < y → u ∉ B → Q u x = true → u ∈ s.1) := by
            constructor
            · intro h u hu; exact h u (by omega)
            · intro h u hu huB hQux
              by_cases hlt : u.val < y
              · exact h u hlt huB hQux
              · exact absurd (by rw [show u = yf from Fin.ext (by dsimp [yf]; omega)]; exact hyB) huB
          exact ⟨mb1, 1 + 0 + 1, by omega, hif1, hmb1B,
            by rw [hmb1_eq _ (by omega) (by omega), h6, if_congr hiff rfl rfl],
            fun a _ h2 h3 => hmb1_eq a h2 h3⟩
        · have hc_th1 := hc_if1.ifZero_then
          have hqyx_lt : y * n + x.val < n * n := by
            calc y * n + x.val < y * n + n := by omega
            _ = (y + 1) * n := by ring
            _ ≤ n * n := Nat.mul_le_mul_right n (by omega)
          have hqyx_le : baseQ n + y * n + x.val ≤ valBound n := by omega
          have eb2 := Exec.arrayLoad (P := P) (B := valBound n) (m := mb1) hc_th1.seq_left
            (by omega) (by omega) (by omega) (by omega)
            (by rw [hmb1_eq _ (by omega) (by omega), h7]; omega)
            (by rw [hmb1_eq _ (by omega) (by omega), hmI']; omega)
            (by rw [hmb1_eq _ (by omega) (by omega), hmb1_eq _ (by omega) (by omega), h7, hmI']; exact hqyx_le)
            (hmb1B _) (by rw [hmb1_eq _ (by omega) (by omega), hmb1_eq _ (by omega) (by omega), h7, hmI']; omega)
          rw [hmb1_eq rT7 (by omega) (by omega), hmb1_eq rI (by omega) (by omega), h7, hmI',
              hmb1_eq (baseQ n + y * n + x.val) (by omega) (by omega),
              hfr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), ← hm0, hQ yf x] at eb2
          let mb2 := Function.update (Function.update mb1 rT9 (baseQ n + y * n + x.val)) rT8 (if Q yf x then 1 else 0)
          have hmb2B : MemB n mb2 := memB_update (memB_update hmb1B hqyx_le) (by split_ifs <;> omega)
          have hmb2_eq : ∀ a, a ≠ rT8 → a ≠ rT9 → mb2 a = m a := fun a h1 h2 => by
            dsimp only [mb2]; rw [Function.update_of_ne h1, Function.update_of_ne h2, hmb1_eq a h1 h2]
          have hc_if2 := hc_th1.seq_right
          by_cases hQyx : Q yf x = true
          · have hc_th2 := hc_if2.ifZero_else
            have eb3 := Exec.arrayLoad (P := P) (B := valBound n) (m := mb2) hc_th2.seq_left
              (by omega) (by omega) (by omega) (by omega)
              (by rw [hmb2_eq _ (by omega) (by omega), hmSK']; omega)
              (by rw [hmb2_eq _ (by omega) (by omega), hmL0]; omega)
              (by rw [hmb2_eq _ (by omega) (by omega), hmb2_eq _ (by omega) (by omega), hmSK', hmL0]; omega)
              (hmb2B _) (by rw [hmb2_eq _ (by omega) (by omega), hmb2_eq _ (by omega) (by omega), hmSK', hmL0]; omega)
            rw [hmb2_eq rStateKey (by omega) (by omega), hmb2_eq rL0 (by omega) (by omega), hmSK', hmL0,
                hmb2_eq (stateAddr + y) (by omega) (by omega),
                hfr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), ← hm0,
                hsk y (by omega), show stateKey s y = if yf ∈ s.1 then 1 else 0 by simp [stateKey, hy, yf]] at eb3
            let mb3 := Function.update (Function.update mb2 rT9 (stateAddr + y)) rT8 (if yf ∈ s.1 then 1 else 0)
            have hmb3B : MemB n mb3 := memB_update (memB_update hmb2B (by omega)) (by split_ifs <;> omega)
            have hmb3_eq : ∀ a, a ≠ rT8 → a ≠ rT9 → mb3 a = m a := fun a h1 h2 => by
              dsimp only [mb3]; rw [Function.update_of_ne h1, Function.update_of_ne h2, hmb2_eq a h1 h2]
            have hc_if3 := hc_th2.seq_right
            by_cases hyI : yf ∈ s.1
            · have hif3 := Exec.ifZero_false (B := valBound n) (m := mb3) (m' := mb3) hc_if3
                (by omega) (by omega) (by simp [Stmt.len]; omega) (by simp [mb3, hyI]) (hmb3B _)
                (by rw [hmb3_eq _ (by omega) (by omega), hmZ]) Exec.nop
              have hif2 := Exec.ifZero_false (B := valBound n) (m := mb2) (m' := mb3) hc_if2
                (by omega) (by omega) (by simp [Stmt.len]; omega) (by simp [mb2, hQyx]) (hmb2B _)
                (by rw [hmb3_eq _ (by omega) (by omega), hmZ]) (by simpa only [Stmt.seqs, Stmt.len, arrayLoad_len] using eb3.seq hif3)
              have hif1 := Exec.ifZero_true (B := valBound n) (m := mb1) hc_if1
                (by omega) (by simp [Stmt.len]; omega) (by simp [mb1, hyB])
                (by simpa only [Stmt.seqs, Stmt.len, arrayLoad_len, ifNz_len] using eb2.seq hif2)
              have hiff : (∀ u : Fin n, u.val < y + 1 → u ∉ B → Q u x = true → u ∈ s.1) ↔
                          (∀ u : Fin n, u.val < y → u ∉ B → Q u x = true → u ∈ s.1) := by
                constructor
                · intro h u hu; exact h u (by omega)
                · intro h u hu huB hQux
                  by_cases hlt : u.val < y
                  · exact h u hlt huB hQux
                  · rw [show u = yf from Fin.ext (by dsimp [yf]; omega)]; exact hyI
              exact ⟨mb3, 1 + (2 + (1 + (2 + (1 + 0 + 1)) + 1)), by omega, hif1, hmb3B,
                by rw [hmb3_eq _ (by omega) (by omega), h6, if_congr hiff rfl rfl],
                fun a _ h2 h3 => hmb3_eq a h2 h3⟩
            · have e_c0 := Exec.const (P := P) (B := valBound n) (m := mb3) hc_if3.ifZero_then (by omega) (by omega)
              have hif3 := Exec.ifZero_true (B := valBound n) (m := mb3) hc_if3
                (by omega) (by simp [Stmt.len]; omega) (by simp [mb3, hyI]) e_c0
              let mb4 := Function.update mb3 rT6 0
              have hmb4B : MemB n mb4 := memB_update hmb3B (by omega)
              have hif2 := Exec.ifZero_false (B := valBound n) (m := mb2) (m' := mb4) hc_if2
                (by omega) (by omega) (by simp [Stmt.len]; omega) (by simp [mb2, hQyx]) (hmb2B _)
                (by dsimp only [mb4]; rw [Function.update_of_ne (by omega), hmb3_eq _ (by omega) (by omega), hmZ])
                (by simpa only [Stmt.seqs, Stmt.len, arrayLoad_len] using eb3.seq hif3)
              have hif1 := Exec.ifZero_true (B := valBound n) (m := mb1) hc_if1
                (by omega) (by simp [Stmt.len]; omega) (by simp [mb1, hyB])
                (by simpa only [Stmt.seqs, Stmt.len, arrayLoad_len, ifNz_len] using eb2.seq hif2)
              have hnot_all : ¬(∀ u : Fin n, u.val < y + 1 → u ∉ B → Q u x = true → u ∈ s.1) := fun h =>
                hyI (h yf (by dsimp [yf]; omega) hyB hQyx)
              exact ⟨mb4, 1 + (2 + (1 + (2 + (1 + 1)) + 1)), by omega, hif1, hmb4B,
                by rw [if_neg hnot_all]; simp [mb4],
                fun a h1 h2 h3 => by dsimp only [mb4]; rw [Function.update_of_ne h1, hmb3_eq a h2 h3]⟩
          · have hQyxf : Q yf x = false := Bool.eq_false_iff.2 hQyx
            have hif2 := Exec.ifZero_true (B := valBound n) (m := mb2) hc_if2
              (by omega) (by simp [Stmt.len]; omega) (by simp [mb2, hQyxf]) Exec.nop
            have hif1 := Exec.ifZero_true (B := valBound n) (m := mb1) hc_if1
              (by omega) (by simp [Stmt.len]; omega) (by simp [mb1, hyB])
              (by simpa only [Stmt.seqs, Stmt.len, arrayLoad_len, ifNz_len] using eb2.seq hif2)
            have hiff : (∀ u : Fin n, u.val < y + 1 → u ∉ B → Q u x = true → u ∈ s.1) ↔
                        (∀ u : Fin n, u.val < y → u ∉ B → Q u x = true → u ∈ s.1) := by
              constructor
              · intro h u hu; exact h u (by omega)
              · intro h u hu huB hQux
                by_cases hlt : u.val < y
                · exact h u hlt huB hQux
                · rw [show u = yf from Fin.ext (by dsimp [yf]; omega), hQyxf] at hQux; cases hQux
            exact ⟨mb2, 1 + (2 + (1 + 0)), by omega, hif1, hmb2B,
              by rw [hmb2_eq _ (by omega) (by omega), h6, if_congr hiff rfl rfl],
              fun a _ h2 h3 => hmb2_eq a h2 h3⟩
      rcases hbr with ⟨m_br, t_br, ht_br, e_br, hmbrB, hmbr6, hmbrFr⟩
      -- 3. add rT7 rT7 rN
      have hmbr7 : m_br rT7 = baseQ n + y * n := by rw [hmbrFr _ (by omega) (by omega) (by omega), h7]
      have hmbrN : m_br rN = n := by rw [hmbrFr _ (by omega) (by omega) (by omega), hmN]
      have e_add := Exec.add (P := P) (B := valBound n) (m := m_br) hcb.seq_right.seq_right
        (by omega) (by omega) (by omega) (by rw [hmbr7]; omega) (by rw [hmbrN]; omega)
      rw [hmbr7, hmbrN] at e_add
      let m_end := Function.update m_br rT7 (baseQ n + y * n + n)
      have hmendB : MemB n m_end := memB_update hmbrB (by omega)
      exact ⟨m_end, 2 + (t_br + 1), by omega,
        by simpa only [Stmt.seqs, Stmt.len, arrayLoad_len] using eb1.seq (e_br.seq e_add),
        ⟨hmendB, by simp only [m_end, Function.update_self]; ring,
         by dsimp only [m_end]; rw [Function.update_of_ne (by omega), hmbr6],
         fun a h1 h2 h3 h4 h5 h6 => by dsimp only [m_end]; rw [Function.update_of_ne h4, hmbrFr a h3 h5 h6, hfr a h1 h2 h3 h4 h5 h6]⟩,
        by dsimp only [m_end]; rw [Function.update_of_ne (by omega), hmbrFr _ (by omega) (by omega) (by omega), hmL0],
        by dsimp only [m_end]; rw [Function.update_of_ne (by omega), hmbrFr _ (by omega) (by omega) (by omega), hmL0R],
        by dsimp only [m_end]; rw [Function.update_of_ne (by omega), hmbrFr _ (by omega) (by omega) (by omega), hmZ],
        by dsimp only [m_end]; rw [Function.update_of_ne (by omega), hmbrFr _ (by omega) (by omega) (by omega), hm1]⟩)
  rcases hfor (by simpa [Stmt.seqs, Stmt.len, Nat.add_assoc] using hc.seq_right.seq_right) m2
    ⟨⟨hm2B, by simp [m2], by simp [m2, m1],
      fun a _ _ h3 h4 _ _ => by dsimp only [m2, m1]; rw [Function.update_of_ne h4, Function.update_of_ne h3, hm0 a]⟩,
     by simp [m2, m1, hSt.rN_eq], by simp [m2, m1, hSt.rZ_eq], by simp [m2, m1, hSt.r1_eq]⟩ with
    ⟨m_end, t_for, ht_for, e_for, ⟨hmendB, _, hmend6, hmendFr⟩, _, _, _, _⟩
  exact ⟨m_end, 1 + (1 + t_for), by have : n * (12 + 4) = 16 * n := by ring
                                    omega,
    by simpa [coreIdealCheckStmt, Stmt.seqs, Stmt.len, Nat.add_assoc] using e1.seq (e2.seq e_for),
    staticInv_frame hSt hmendB
      (fun r hr => by rw [hmendFr r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega), ← hm0])
      (fun a h1 _ => by rw [hmendFr a (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega), ← hm0]),
    fun i j => by rw [hmendFr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), ← hm0]; exact hQ i j,
    by simpa [Fin.isLt] using hmend6, hmendFr⟩

/-- Check `upperCore` deadline for `x` (`rI = x.val`): if `rT6 = ok` is `1` and `(s.2 (some x)).val > 0`
    and `∃ v ∈ B, R v x = true`, clears `rT6 := 0`. -/
private lemma hoare_coreUpperCheck {P : List Instr} {base n : ℕ}
    {R : Fin n → Fin n → Bool} {B : Finset (Fin n)}
    {s : DPState n} {x : Fin n} {stateAddr : ℕ} {ok : Bool} {m0 : ℕ → ℕ}
    (hbl : base + 35 ≤ valBound n)
    (hsa_ge : 64 ≤ stateAddr) (hsa_le : stateAddr + (2 * n + 1) ≤ valBound n) :
    Hoare P base (valBound n) coreUpperCheckStmt
      (fun m => StaticInv n R B m ∧ m rI = x.val ∧ m rStateKey = stateAddr ∧
        m rT6 = (if ok then 1 else 0) ∧
        (∀ l < 2 * n + 1, m (stateAddr + l) = stateKey s l) ∧ ∀ a, m a = m0 a)
      (fun m => StaticInv n R B m ∧
        m rT6 = (if ok = true ∧ ((∃ v ∈ B, R v x = true) → (s.2 (some x)).val = 0) then 1 else 0) ∧
        (∀ a, a ≠ rL0 → a ≠ rL0Rem → a ≠ rT6 → a ≠ rT7 → a ≠ rT8 → a ≠ rT9 → m a = m0 a))
      (14 * n + 16) := by
  have hB1000 := valBound_ge_1000 n
  have hrN : rN = 0 := rfl; have hrZ : rZ = 1 := rfl; have hr1 : r1 = 2 := rfl
  have hrBR : rBaseR = 8 := rfl; have hrBB : rBaseB = 9 := rfl; have hrSK : rStateKey = 27 := rfl
  have hrI : rI = 30 := rfl; have hrT6 : rT6 = 42 := rfl; have hrT7 : rT7 = 43 := rfl
  have hrT8 : rT8 = 44 := rfl; have hrT9 : rT9 = 45 := rfl
  have hrL0 : rL0 = 50 := rfl; have hrL0Rem : rL0Rem = 51 := rfl; have hr2N : r2N = 54 := rfl
  have hn_le : n ≤ valBound n := by have := valBound_ge_heapBase n; unfold heapBase at this; omega
  have hbr_ge : 64 ≤ baseR n := by unfold baseR; omega
  have hbb_ge : 64 ≤ baseB n := by unfold baseB; omega
  intro hc m ⟨hSt, hmI, hmSK, hm6, hsk, hm0⟩
  by_cases hok : ok = true
  · subst hok
    have hc_th := hc.ifZero_else
    simp only [Stmt.seqs] at hc_th
    -- 1. add rT8 rStateKey rN
    have e1 := Exec.add (P := P) (B := valBound n) (m := m) hc_th.seq_left
      (by omega) (by omega) (by omega) (by rw [hmSK]; omega) (by rw [hSt.rN_eq]; omega)
    rw [hmSK, hSt.rN_eq] at e1
    let m1 := Function.update m rT8 (stateAddr + n)
    have hm1B : MemB n m1 := memB_update hSt.memB (by omega)
    -- 2. arrayLoad rT8 rT8 rI rT9
    have e2 := Exec.arrayLoad (P := P) (B := valBound n) (m := m1) hc_th.seq_right.seq_left
      (by omega) (by omega) (by omega) (by omega) (by simp [m1]; omega) (by simp [m1, hmI]; omega)
      (by simp [m1, hmI]; omega) (hm1B _) (by simp [m1, hmI]; omega)
    have hm1_qx : m1 (stateAddr + n + x.val) = (s.2 (some x)).val := by
      dsimp only [m1]
      rw [Function.update_of_ne (by omega), show stateAddr + n + x.val = stateAddr + (n + x.val) by omega,
          hsk (n + x.val) (by omega), stateKey_n_add s x.val (by omega)]
      simp [optOfNat, x.isLt]
    rw [show m1 rT8 = stateAddr + n by simp [m1], show m1 rI = x.val by simp [m1, hmI], hm1_qx] at e2
    let m2 := Function.update (Function.update m1 rT9 (stateAddr + n + x.val)) rT8 (s.2 (some x)).val
    have hm2B : MemB n m2 := memB_update (memB_update hm1B (by omega)) (by have := (s.2 (some x)).isLt; omega)
    have hm2_eq : ∀ a, a ≠ rT8 → a ≠ rT9 → m2 a = m a := fun a h1 h2 => by
      dsimp only [m2, m1]; rw [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h1]
    have hc_if2 := hc_th.seq_right.seq_right
    by_cases hqx0 : (s.2 (some x)).val = 0
    · have hif2 := Exec.ifZero_true (B := valBound n) (m := m2) hc_if2
        (by omega) (by simp [Stmt.seqs, Stmt.len]; omega) (by simp [m2, hqx0]) Exec.nop
      have hif1 := Exec.ifZero_false (B := valBound n) (m := m) (m' := m2) hc
        (by omega) (by omega) (by simp [Stmt.seqs, Stmt.len]; omega) (by simp [hm6]) (hSt.memB _)
        (by rw [hm2_eq _ (by omega) (by omega), hSt.rZ_eq])
        (by simpa only [Stmt.seqs, Stmt.len, arrayLoad_len, ifNz_len] using e1.seq (e2.seq hif2))
      exact ⟨m2, 1 + (1 + (2 + (1 + 0))) + 1, by omega, hif1,
        staticInv_frame hSt hm2B
          (fun r hr => hm2_eq r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega))
          (fun a h1 _ => hm2_eq a (by unfold baseR at h1; omega) (by unfold baseR at h1; omega)),
        by rw [hm2_eq _ (by omega) (by omega), hm6]; simp [hqx0],
        fun a _ _ _ _ h5 h6 => by rw [hm2_eq a h5 h6, hm0 a]⟩
    · have hc_th2 := hc_if2.ifZero_else
      -- 3a. mov rZ rT7 rBaseR
      have e3 := Exec.mov (P := P) (B := valBound n) (m := m2) hc_th2.seq_left
        (by omega) (by omega) (by omega)
        (by rw [hm2_eq _ (by omega) (by omega), hSt.rZ_eq])
        (by rw [hm2_eq _ (by omega) (by omega), hSt.rBR_eq]; have := baseR_add_nn_le n; omega)
      rw [hm2_eq rBaseR (by omega) (by omega), hSt.rBR_eq] at e3
      let m3 := Function.update m2 rT7 (baseR n)
      have hm3B : MemB n m3 := memB_update hm2B (by have := baseR_add_nn_le n; omega)
      -- 3b. forRange v = 0..n-1
      have hfor := Hoare.forRange (P := P) (base := base + 1 + 1 + 2 + 1 + 1) (rZ := rZ) (r1 := r1)
        (idx := rL0) (rem := rL0Rem) (lim := rN) (B := valBound n) (N := n) (stepCap := 10)
        (body := .seqs [
          .arrayLoad rT8 rBaseB rL0 rT9,
          .ifNz rZ rT8
            (.seqs [
              .arrayLoad rT8 rT7 rI rT9,
              .ifNz rZ rT8 (.const rT6 0) .nop
            ])
            .nop,
          .add rT7 rT7 rN
        ])
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hn_le
        (by simp [Stmt.seqs, Stmt.len]; omega)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (Inv := fun k m => MemB n m ∧ m rT7 = baseR n + k * n ∧
          m rT6 = (if ∀ v : Fin n, v.val < k → v ∈ B → R v x = false then 1 else 0) ∧
          (∀ a, a ≠ rL0 → a ≠ rL0Rem → a ≠ rT6 → a ≠ rT7 → a ≠ rT8 → a ≠ rT9 → m a = m0 a))
        (hInv_init := fun m ⟨hmB, h7, h6, hfr⟩ _ _ _ =>
          ⟨memB_update (memB_update hmB (by omega)) hn_le, by simp [h7], by simp [h6],
           fun a h1 h2 h3 h4 h5 h6 => by rw [Function.update_of_ne h2, Function.update_of_ne h1, hfr a h1 h2 h3 h4 h5 h6]⟩)
        (hInv_step := fun k hk m ⟨hmB, h7, h6, hfr⟩ _ _ _ _ =>
          ⟨memB_update (memB_update hmB (by omega)) (by omega), by simp [h7], by simp [h6],
           fun a h1 h2 h3 h4 h5 h6 => by rw [Function.update_of_ne h2, Function.update_of_ne h1, hfr a h1 h2 h3 h4 h5 h6]⟩)
        (hbody := fun v hv hcb m ⟨⟨hmB, h7, h6, hfr⟩, hmL0, hmL0R, hmZ, hm1⟩ => by
          simp only [Stmt.seqs] at hcb
          let vf : Fin n := ⟨v, hv⟩
          have hbb_le : baseB n + v ≤ valBound n := by have := baseB_add_n_le n; omega
          have hv_mul : (v + 1) * n = v * n + n := by ring
          have hv_next_le : baseR n + (v + 1) * n ≤ valBound n := by
            have := baseR_add_nn_le n; have : (v + 1) * n ≤ n * n := Nat.mul_le_mul_right n (by omega); omega
          have hmN : m rN = n := by rw [hfr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), ← hm0, hSt.rN_eq]
          have hmBB : m rBaseB = baseB n := by rw [hfr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), ← hm0, hSt.rBB_eq]
          have hmI' : m rI = x.val := by rw [hfr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), ← hm0, hmI]
          have eb1 := Exec.arrayLoad (P := P) (B := valBound n) (m := m) hcb.seq_left
            (by omega) (by omega) (by omega) (by omega) (by rw [hmBB]; have := baseB_add_n_le n; omega)
            (by rw [hmL0]; omega) (by rw [hmBB, hmL0]; exact hbb_le) (hmB _) (by rw [hmBB, hmL0]; omega)
          rw [hmBB, hmL0, hfr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), ← hm0, hSt.B_ind vf] at eb1
          let mb1 := Function.update (Function.update m rT9 (baseB n + v)) rT8 (if vf ∈ B then 1 else 0)
          have hmb1B : MemB n mb1 := memB_update (memB_update hmB hbb_le) (by split_ifs <;> omega)
          have hmb1_eq : ∀ a, a ≠ rT8 → a ≠ rT9 → mb1 a = m a := fun a h1 h2 => by
            dsimp only [mb1]; rw [Function.update_of_ne h1, Function.update_of_ne h2]
          have hbr : ∃ m_br t_br, t_br ≤ 7 ∧
              Exec P (base + 1 + 1 + 2 + 1 + 1 + 3 + 2)
                (Stmt.ifNz rZ rT8 ((Stmt.arrayLoad rT8 rT7 rI rT9).seq (Stmt.ifNz rZ rT8 (Stmt.const rT6 0) Stmt.nop)) Stmt.nop).len
                (valBound n) mb1 m_br t_br ∧
              MemB n m_br ∧
              m_br rT6 = (if ∀ u : Fin n, u.val < v + 1 → u ∈ B → R u x = false then 1 else 0) ∧
              (∀ a, a ≠ rT6 → a ≠ rT8 → a ≠ rT9 → m_br a = m a) := by
            have hc_if1 := hcb.seq_right.seq_left
            by_cases hvB : vf ∈ B
            · have hc_th1 := hc_if1.ifZero_else
              have hrvx_lt : v * n + x.val < n * n := by
                calc v * n + x.val < v * n + n := by omega
                _ = (v + 1) * n := by ring
                _ ≤ n * n := Nat.mul_le_mul_right n (by omega)
              have hrvx_le : baseR n + v * n + x.val ≤ valBound n := by have := baseR_add_nn_le n; omega
              have eb2 := Exec.arrayLoad (P := P) (B := valBound n) (m := mb1) hc_th1.seq_left
                (by omega) (by omega) (by omega) (by omega) (by rw [hmb1_eq _ (by omega) (by omega), h7]; omega)
                (by rw [hmb1_eq _ (by omega) (by omega), hmI']; omega)
                (by rw [hmb1_eq _ (by omega) (by omega), hmb1_eq _ (by omega) (by omega), h7, hmI']; exact hrvx_le)
                (hmb1B _) (by rw [hmb1_eq _ (by omega) (by omega), hmb1_eq _ (by omega) (by omega), h7, hmI']; omega)
              rw [hmb1_eq rT7 (by omega) (by omega), hmb1_eq rI (by omega) (by omega), h7, hmI',
                  hmb1_eq (baseR n + v * n + x.val) (by omega) (by omega),
                  hfr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), ← hm0, hSt.R_mat vf x] at eb2
              let mb2 := Function.update (Function.update mb1 rT9 (baseR n + v * n + x.val)) rT8 (if R vf x then 1 else 0)
              have hmb2B : MemB n mb2 := memB_update (memB_update hmb1B hrvx_le) (by split_ifs <;> omega)
              have hmb2_eq : ∀ a, a ≠ rT8 → a ≠ rT9 → mb2 a = m a := fun a h1 h2 => by
                dsimp only [mb2]; rw [Function.update_of_ne h1, Function.update_of_ne h2, hmb1_eq a h1 h2]
              have hc_if2 := hc_th1.seq_right
              by_cases hRvx : R vf x = true
              · have e_c0 := Exec.const (P := P) (B := valBound n) (m := mb2) hc_if2.ifZero_else (by omega) (by omega)
                let mb3 := Function.update mb2 rT6 0
                have hmb3B : MemB n mb3 := memB_update hmb2B (by omega)
                have hif2 := Exec.ifZero_false (B := valBound n) (m := mb2) (m' := mb3) hc_if2
                  (by omega) (by omega) (by simp [Stmt.len]; omega) (by simp [mb2, hRvx]) (hmb2B _)
                  (by dsimp only [mb3]; rw [Function.update_of_ne (by omega), hmb2_eq _ (by omega) (by omega), hmZ]) e_c0
                have hif1 := Exec.ifZero_false (B := valBound n) (m := mb1) (m' := mb3) hc_if1
                  (by omega) (by omega) (by simp [Stmt.len]; omega) (by simp [mb1, hvB]) (hmb1B _)
                  (by dsimp only [mb3]; rw [Function.update_of_ne (by omega), hmb2_eq _ (by omega) (by omega), hmZ])
                  (by simpa only [Stmt.seqs, Stmt.len, arrayLoad_len, ifNz_len] using eb2.seq hif2)
                have hnot_all : ¬(∀ u : Fin n, u.val < v + 1 → u ∈ B → R u x = false) := fun h => by
                  have := h vf (by dsimp [vf]; omega) hvB; rw [hRvx] at this; cases this
                exact ⟨mb3, 1 + (2 + (1 + 1 + 1)) + 1, by omega, hif1, hmb3B,
                  by rw [if_neg hnot_all]; simp [mb3],
                  fun a h1 h2 h3 => by dsimp only [mb3]; rw [Function.update_of_ne h1, hmb2_eq a h2 h3]⟩
              · have hRvxf : R vf x = false := Bool.eq_false_iff.2 hRvx
                have hif2 := Exec.ifZero_true (B := valBound n) (m := mb2) hc_if2
                  (by omega) (by simp [Stmt.len]; omega) (by simp [mb2, hRvxf]) Exec.nop
                have hif1 := Exec.ifZero_false (B := valBound n) (m := mb1) (m' := mb2) hc_if1
                  (by omega) (by omega) (by simp [Stmt.len]; omega) (by simp [mb1, hvB]) (hmb1B _)
                  (by rw [hmb2_eq _ (by omega) (by omega), hmZ])
                  (by simpa only [Stmt.seqs, Stmt.len, arrayLoad_len, ifNz_len] using eb2.seq hif2)
                have hiff : (∀ u : Fin n, u.val < v + 1 → u ∈ B → R u x = false) ↔
                            (∀ u : Fin n, u.val < v → u ∈ B → R u x = false) := by
                  constructor
                  · intro h u hu; exact h u (by omega)
                  · intro h u hu huB
                    by_cases hlt : u.val < v
                    · exact h u hlt huB
                    · rw [show u = vf from Fin.ext (by dsimp [vf]; omega)]; exact hRvxf
                exact ⟨mb2, 1 + (2 + (1 + 0)) + 1, by omega, hif1, hmb2B,
                  by rw [hmb2_eq _ (by omega) (by omega), h6, if_congr hiff rfl rfl],
                  fun a _ h2 h3 => hmb2_eq a h2 h3⟩
            · have hif1 := Exec.ifZero_true (B := valBound n) (m := mb1) hc_if1
                (by omega) (by simp [Stmt.len]; omega) (by simp [mb1, hvB]) Exec.nop
              have hiff : (∀ u : Fin n, u.val < v + 1 → u ∈ B → R u x = false) ↔
                          (∀ u : Fin n, u.val < v → u ∈ B → R u x = false) := by
                constructor
                · intro h u hu; exact h u (by omega)
                · intro h u hu huB
                  by_cases hlt : u.val < v
                  · exact h u hlt huB
                  · exact absurd (by rw [show u = vf from Fin.ext (by dsimp [vf]; omega)] at huB; exact huB) hvB
              exact ⟨mb1, 1 + 0, by omega, hif1, hmb1B,
                by rw [hmb1_eq _ (by omega) (by omega), h6, if_congr hiff rfl rfl],
                fun a _ h2 h3 => hmb1_eq a h2 h3⟩
          rcases hbr with ⟨m_br, t_br, ht_br, e_br, hmbrB, hmbr6, hmbrFr⟩
          have hmbr7 : m_br rT7 = baseR n + v * n := by rw [hmbrFr _ (by omega) (by omega) (by omega), h7]
          have hmbrN : m_br rN = n := by rw [hmbrFr _ (by omega) (by omega) (by omega), hmN]
          have e_add := Exec.add (P := P) (B := valBound n) (m := m_br) hcb.seq_right.seq_right
            (by omega) (by omega) (by omega) (by rw [hmbr7]; omega) (by rw [hmbrN]; omega)
          rw [hmbr7, hmbrN] at e_add
          let m_end := Function.update m_br rT7 (baseR n + v * n + n)
          have hmendB : MemB n m_end := memB_update hmbrB (by omega)
          exact ⟨m_end, 2 + (t_br + 1), by omega,
            by simpa only [Stmt.seqs, Stmt.len, arrayLoad_len] using eb1.seq (e_br.seq e_add),
            ⟨hmendB, by simp only [m_end, Function.update_self]; ring,
             by dsimp only [m_end]; rw [Function.update_of_ne (by omega), hmbr6],
             fun a h1 h2 h3 h4 h5 h6 => by dsimp only [m_end]; rw [Function.update_of_ne h4, hmbrFr a h3 h5 h6, hfr a h1 h2 h3 h4 h5 h6]⟩,
            by dsimp only [m_end]; rw [Function.update_of_ne (by omega), hmbrFr _ (by omega) (by omega) (by omega), hmL0],
            by dsimp only [m_end]; rw [Function.update_of_ne (by omega), hmbrFr _ (by omega) (by omega) (by omega), hmL0R],
            by dsimp only [m_end]; rw [Function.update_of_ne (by omega), hmbrFr _ (by omega) (by omega) (by omega), hmZ],
            by dsimp only [m_end]; rw [Function.update_of_ne (by omega), hmbrFr _ (by omega) (by omega) (by omega), hm1]⟩)
      rcases hfor (by simpa [Stmt.seqs, Stmt.len, Nat.add_assoc] using hc_th2.seq_right) m3
        ⟨⟨hm3B, by simp [m3], by dsimp only [m3]; rw [Function.update_of_ne (by omega), hm2_eq _ (by omega) (by omega), hm6]; simp,
          fun a _ _ _ h4 h5 h6 => by dsimp only [m3]; rw [Function.update_of_ne h4, hm2_eq a h5 h6, hm0 a]⟩,
         by dsimp only [m3]; rw [Function.update_of_ne (by omega), hm2_eq _ (by omega) (by omega), hSt.rN_eq],
         by dsimp only [m3]; rw [Function.update_of_ne (by omega), hm2_eq _ (by omega) (by omega), hSt.rZ_eq],
         by dsimp only [m3]; rw [Function.update_of_ne (by omega), hm2_eq _ (by omega) (by omega), hSt.r1_eq]⟩ with
        ⟨m_end, t_for, ht_for, e_for, ⟨hmendB, _, hmend6, hmendFr⟩, _, _, hmendZ, _⟩
      have hif2 := Exec.ifZero_false (B := valBound n) (m := m2) (m' := m_end) hc_if2
        (by omega) (by omega) (by simp [Stmt.len]; omega) (by simp [m2, hqx0]) (hm2B _) hmendZ
        (by simpa only [Stmt.seqs, Stmt.len, mov_len, arrayLoad_len, ifNz_len] using e3.seq e_for)
      have hif1 := Exec.ifZero_false (B := valBound n) (m := m) (m' := m_end) hc
        (by omega) (by omega) (by simp [Stmt.seqs, Stmt.len]; omega) (by simp [hm6]) (hSt.memB _) hmendZ
        (by simpa only [Stmt.seqs, Stmt.len, arrayLoad_len, ifNz_len] using e1.seq (e2.seq hif2))
      have hiff_end : (∀ v : Fin n, v.val < n → v ∈ B → R v x = false) ↔
          ((∃ v ∈ B, R v x = true) → (s.2 (some x)).val = 0) := by
        constructor
        · rintro hall ⟨v, hvB, hRvx⟩
          have := hall v v.isLt hvB; rw [hRvx] at this; cases this
        · intro h v _ hvB
          by_contra hne
          exact hqx0 (h ⟨v, hvB, Bool.eq_true_of_not_eq_false hne⟩)
      have ht_bound : n * (10 + 4) = 14 * n := by ring
      exact ⟨m_end, 1 + (1 + (2 + (1 + (1 + t_for) + 1))) + 1, by omega, hif1,
        staticInv_frame hSt hmendB
          (fun r hr => by rw [hmendFr r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega), ← hm0])
          (fun a h1 _ => by rw [hmendFr a (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega), ← hm0]),
        by rw [hmend6, if_congr hiff_end rfl rfl]; simp, hmendFr⟩
  · have hokf : ok = false := Bool.eq_false_iff.2 hok
    have hif1 := Exec.ifZero_true (B := valBound n) (m := m) hc
      (by omega) (by simp [Stmt.seqs, Stmt.len]; omega) (by simp [hm6, hokf]) Exec.nop
    exact ⟨m, 1 + 0, by omega, hif1, hSt, by simp [hm6, hokf], fun a _ _ _ _ _ _ => hm0 a⟩

/-- Inner `z`-loop checking `∀ z ∉ B, R z v = true → z = x ∨ z ∈ s.1`.
    Sets `rT10 := 1` iff true, preserving everything outside `rL1, rL1Rem, rT8, rT10..rT13`. -/
private lemma hoare_coreRelInnerZ {P : List Instr} {base n : ℕ}
    {R : Fin n → Fin n → Bool} {B : Finset (Fin n)}
    {s : DPState n} {x v : Fin n} {stateAddr : ℕ} {m0 : ℕ → ℕ}
    (hbl : base + 40 ≤ valBound n)
    (hsa_ge : 64 ≤ stateAddr) (hsa_le : stateAddr + (2 * n + 1) ≤ valBound n) :
    Hoare P base (valBound n) coreRelInnerZStmt
      (fun m => StaticInv n R B m ∧ m rI = x.val ∧ m rL0 = v.val ∧ m rStateKey = stateAddr ∧
        (∀ l < 2 * n + 1, m (stateAddr + l) = stateKey s l) ∧ ∀ a, m a = m0 a)
      (fun m => StaticInv n R B m ∧
        m rT10 = (if ∀ z : Fin n, z ∉ B → R z v = true → z = x ∨ z ∈ s.1 then 1 else 0) ∧
        (∀ a, a ≠ rL1 → a ≠ rL1Rem → a ≠ rT8 → a ≠ rT10 → a ≠ rT11 → a ≠ rT12 → a ≠ rT13 → m a = m0 a))
      (28 * n + 10) := by
  have hB1000 := valBound_ge_1000 n
  have hrN : rN = 0 := rfl; have hrZ : rZ = 1 := rfl; have hr1 : r1 = 2 := rfl
  have hrBR : rBaseR = 8 := rfl; have hrBB : rBaseB = 9 := rfl; have hrSK : rStateKey = 27 := rfl
  have hrI : rI = 30 := rfl; have hrT8 : rT8 = 44 := rfl
  have hrT10 : rT10 = 46 := rfl; have hrT11 : rT11 = 47 := rfl; have hrT12 : rT12 = 48 := rfl; have hrT13 : rT13 = 49 := rfl
  have hrL0 : rL0 = 50 := rfl; have hrL1 : rL1 = 52 := rfl; have hrL1Rem : rL1Rem = 53 := rfl; have hr2N : r2N = 54 := rfl
  have hn_le : n ≤ valBound n := by have := valBound_ge_heapBase n; unfold heapBase at this; omega
  have hbr_ge : 64 ≤ baseR n := by unfold baseR; omega
  have hbb_ge : 64 ≤ baseB n := by unfold baseB; omega
  intro hc m ⟨hSt, hmI, hmL0, hmSK, hsk, hm0⟩
  simp only [coreRelInnerZStmt, Stmt.seqs] at hc
  have e1 := Exec.const (P := P) (B := valBound n) (m := m) hc.seq_left (by omega) (by omega)
  let m1 := Function.update m rT10 1
  have hm1B : MemB n m1 := memB_update hSt.memB (by omega)
  have e2 := Exec.mov (P := P) (B := valBound n) (m := m1) hc.seq_right.seq_left
    (by omega) (by omega) (by omega) (by simp [m1, hSt.rZ_eq]) (by simp [m1, hSt.rBR_eq]; have := baseR_add_nn_le n; omega)
  rw [show m1 rBaseR = baseR n by simp [m1, hSt.rBR_eq]] at e2
  let m2 := Function.update m1 rT11 (baseR n)
  have hm2B : MemB n m2 := memB_update hm1B (by have := baseR_add_nn_le n; omega)
  have hfor := Hoare.forRange (P := P) (base := base + 1 + 1) (rZ := rZ) (r1 := r1)
    (idx := rL1) (rem := rL1Rem) (lim := rN) (B := valBound n) (N := n) (stepCap := 24)
    (body := .seqs [
      .arrayLoad rT12 rBaseB rL1 rT13,
      .ifZero rZ rT12
        (.seqs [
          .arrayLoad rT12 rT11 rL0 rT13,
          .ifNz rZ rT12
            (.seqs [
              .arrayLoad rT12 rStateKey rL1 rT13,
              .ifZero rZ rT12
                (.seqs [
                  stmtEq rT12 rL1 rI rT8 rT13,
                  .ifZero rZ rT12 (.const rT10 0) .nop
                ])
                .nop
            ])
            .nop
        ])
        .nop,
      .add rT11 rT11 rN
    ])
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hn_le
    (by simp [stmtEq, Stmt.seqs, Stmt.len]; omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Inv := fun k m => MemB n m ∧ m rT11 = baseR n + k * n ∧
      m rT10 = (if ∀ z : Fin n, z.val < k → z ∉ B → R z v = true → z = x ∨ z ∈ s.1 then 1 else 0) ∧
      (∀ a, a ≠ rL1 → a ≠ rL1Rem → a ≠ rT8 → a ≠ rT10 → a ≠ rT11 → a ≠ rT12 → a ≠ rT13 → m a = m0 a))
    (hInv_init := fun m ⟨hmB, h11, h10, hfr⟩ _ _ _ =>
      ⟨memB_update (memB_update hmB (by omega)) hn_le, by simp [h11], by simp [h10],
       fun a h1 h2 h3 h4 h5 h6 h7 => by rw [Function.update_of_ne h2, Function.update_of_ne h1, hfr a h1 h2 h3 h4 h5 h6 h7]⟩)
    (hInv_step := fun k hk m ⟨hmB, h11, h10, hfr⟩ _ _ _ _ =>
      ⟨memB_update (memB_update hmB (by omega)) (by omega), by simp [h11], by simp [h10],
       fun a h1 h2 h3 h4 h5 h6 h7 => by rw [Function.update_of_ne h2, Function.update_of_ne h1, hfr a h1 h2 h3 h4 h5 h6 h7]⟩)
    (hbody := fun z hz hcb m ⟨⟨hmB, h11, h10, hfr⟩, hmL1, hmL1R, hmZ, hm1⟩ => by
      simp only [Stmt.seqs] at hcb
      let zf : Fin n := ⟨z, hz⟩
      have hbb_le : baseB n + z ≤ valBound n := by have := baseB_add_n_le n; omega
      have hz_mul : (z + 1) * n = z * n + n := by ring
      have hz_next_le : baseR n + (z + 1) * n ≤ valBound n := by
        have := baseR_add_nn_le n; have : (z + 1) * n ≤ n * n := Nat.mul_le_mul_right n (by omega); omega
      have hmN : m rN = n := by rw [hfr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), ← hm0, hSt.rN_eq]
      have hmBB : m rBaseB = baseB n := by rw [hfr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), ← hm0, hSt.rBB_eq]
      have hmI' : m rI = x.val := by rw [hfr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), ← hm0, hmI]
      have hmL0' : m rL0 = v.val := by rw [hfr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), ← hm0, hmL0]
      have hmSK' : m rStateKey = stateAddr := by rw [hfr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), ← hm0, hmSK]
      -- 1. load B[z]
      have eb1 := Exec.arrayLoad (P := P) (B := valBound n) (m := m) hcb.seq_left
        (by omega) (by omega) (by omega) (by omega) (by rw [hmBB]; have := baseB_add_n_le n; omega)
        (by rw [hmL1]; omega) (by rw [hmBB, hmL1]; exact hbb_le) (hmB _) (by rw [hmBB, hmL1]; omega)
      rw [hmBB, hmL1, hfr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), ← hm0, hSt.B_ind zf] at eb1
      let mb1 := Function.update (Function.update m rT13 (baseB n + z)) rT12 (if zf ∈ B then 1 else 0)
      have hmb1B : MemB n mb1 := memB_update (memB_update hmB hbb_le) (by split_ifs <;> omega)
      have hmb1_eq : ∀ a, a ≠ rT12 → a ≠ rT13 → mb1 a = m a := fun a h1 h2 => by
        dsimp only [mb1]; rw [Function.update_of_ne h1, Function.update_of_ne h2]
      have hbr : ∃ m_br t_br, t_br ≤ 20 ∧
          Exec P (base + 1 + 1 + 3 + 2)
            (Stmt.ifZero rZ rT12
              ((Stmt.arrayLoad rT12 rT11 rL0 rT13).seq
                (Stmt.ifNz rZ rT12
                  ((Stmt.arrayLoad rT12 rStateKey rL1 rT13).seq
                    (Stmt.ifZero rZ rT12
                      ((stmtEq rT12 rL1 rI rT8 rT13).seq (Stmt.ifZero rZ rT12 (Stmt.const rT10 0) Stmt.nop))
                      Stmt.nop))
                  Stmt.nop))
              Stmt.nop).len (valBound n) mb1 m_br t_br ∧
          MemB n m_br ∧
          m_br rT10 = (if ∀ u : Fin n, u.val < z + 1 → u ∉ B → R u v = true → u = x ∨ u ∈ s.1 then 1 else 0) ∧
          (∀ a, a ≠ rT8 → a ≠ rT10 → a ≠ rT12 → a ≠ rT13 → m_br a = m a) := by
        have hc_if1 := hcb.seq_right.seq_left
        by_cases hzB : zf ∈ B
        · have hif1 := Exec.ifZero_false (B := valBound n) (m := mb1) (m' := mb1) hc_if1
            (by omega) (by omega) (by simp [stmtEq, Stmt.seqs, Stmt.len]; omega) (by simp [mb1, hzB]) (hmb1B _)
            (by rw [hmb1_eq _ (by omega) (by omega), hmZ]) Exec.nop
          have hiff : (∀ u : Fin n, u.val < z + 1 → u ∉ B → R u v = true → u = x ∨ u ∈ s.1) ↔
                      (∀ u : Fin n, u.val < z → u ∉ B → R u v = true → u = x ∨ u ∈ s.1) := by
            constructor
            · intro h u hu; exact h u (by omega)
            · intro h u hu huB hRuv
              by_cases hlt : u.val < z
              · exact h u hlt huB hRuv
              · exact absurd (by rw [show u = zf from Fin.ext (by dsimp [zf]; omega)]; exact hzB) huB
          exact ⟨mb1, 1 + 0 + 1, by omega, hif1, hmb1B,
            by rw [hmb1_eq _ (by omega) (by omega), h10, if_congr hiff rfl rfl],
            fun a _ _ h3 h4 => hmb1_eq a h3 h4⟩
        · have hc_th1 := hc_if1.ifZero_then
          have hrzv_lt : z * n + v.val < n * n := by
            calc z * n + v.val < z * n + n := by omega
            _ = (z + 1) * n := by ring
            _ ≤ n * n := Nat.mul_le_mul_right n (by omega)
          have hrzv_le : baseR n + z * n + v.val ≤ valBound n := by have := baseR_add_nn_le n; omega
          have eb2 := Exec.arrayLoad (P := P) (B := valBound n) (m := mb1) hc_th1.seq_left
            (by omega) (by omega) (by omega) (by omega)
            (by rw [hmb1_eq _ (by omega) (by omega), h11]; omega)
            (by rw [hmb1_eq _ (by omega) (by omega), hmL0']; omega)
            (by rw [hmb1_eq _ (by omega) (by omega), hmb1_eq _ (by omega) (by omega), h11, hmL0']; exact hrzv_le)
            (hmb1B _) (by rw [hmb1_eq _ (by omega) (by omega), hmb1_eq _ (by omega) (by omega), h11, hmL0']; omega)
          rw [hmb1_eq rT11 (by omega) (by omega), hmb1_eq rL0 (by omega) (by omega), h11, hmL0',
              hmb1_eq (baseR n + z * n + v.val) (by omega) (by omega),
              hfr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), ← hm0, hSt.R_mat zf v] at eb2
          let mb2 := Function.update (Function.update mb1 rT13 (baseR n + z * n + v.val)) rT12 (if R zf v then 1 else 0)
          have hmb2B : MemB n mb2 := memB_update (memB_update hmb1B hrzv_le) (by split_ifs <;> omega)
          have hmb2_eq : ∀ a, a ≠ rT12 → a ≠ rT13 → mb2 a = m a := fun a h1 h2 => by
            dsimp only [mb2]; rw [Function.update_of_ne h1, Function.update_of_ne h2, hmb1_eq a h1 h2]
          have hc_if2 := hc_th1.seq_right
          by_cases hRzv : R zf v = true
          · have hc_th2 := hc_if2.ifZero_else
            have eb3 := Exec.arrayLoad (P := P) (B := valBound n) (m := mb2) hc_th2.seq_left
              (by omega) (by omega) (by omega) (by omega)
              (by rw [hmb2_eq _ (by omega) (by omega), hmSK']; omega)
              (by rw [hmb2_eq _ (by omega) (by omega), hmL1]; omega)
              (by rw [hmb2_eq _ (by omega) (by omega), hmb2_eq _ (by omega) (by omega), hmSK', hmL1]; omega)
              (hmb2B _) (by rw [hmb2_eq _ (by omega) (by omega), hmb2_eq _ (by omega) (by omega), hmSK', hmL1]; omega)
            rw [hmb2_eq rStateKey (by omega) (by omega), hmb2_eq rL1 (by omega) (by omega), hmSK', hmL1,
                hmb2_eq (stateAddr + z) (by omega) (by omega),
                hfr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), ← hm0,
                hsk z (by omega), show stateKey s z = if zf ∈ s.1 then 1 else 0 by simp [stateKey, hz, zf]] at eb3
            let mb3 := Function.update (Function.update mb2 rT13 (stateAddr + z)) rT12 (if zf ∈ s.1 then 1 else 0)
            have hmb3B : MemB n mb3 := memB_update (memB_update hmb2B (by omega)) (by split_ifs <;> omega)
            have hmb3_eq : ∀ a, a ≠ rT12 → a ≠ rT13 → mb3 a = m a := fun a h1 h2 => by
              dsimp only [mb3]; rw [Function.update_of_ne h1, Function.update_of_ne h2, hmb2_eq a h1 h2]
            have hc_if3 := hc_th2.seq_right
            by_cases hzI : zf ∈ s.1
            · have hif3 := Exec.ifZero_false (B := valBound n) (m := mb3) (m' := mb3) hc_if3
                (by omega) (by omega) (by simp [stmtEq, Stmt.seqs, Stmt.len]; omega) (by simp [mb3, hzI]) (hmb3B _)
                (by rw [hmb3_eq _ (by omega) (by omega), hmZ]) Exec.nop
              have hif2 := Exec.ifZero_false (B := valBound n) (m := mb2) (m' := mb3) hc_if2
                (by omega) (by omega) (by simp [stmtEq, Stmt.seqs, Stmt.len]; omega) (by simp [mb2, hRzv]) (hmb2B _)
                (by rw [hmb3_eq _ (by omega) (by omega), hmZ]) (by simpa only [Stmt.seqs, Stmt.len, arrayLoad_len] using eb3.seq hif3)
              have hif1 := Exec.ifZero_true (B := valBound n) (m := mb1) hc_if1
                (by omega) (by simp [stmtEq, Stmt.seqs, Stmt.len]; omega) (by simp [mb1, hzB])
                (by simpa only [Stmt.seqs, Stmt.len, arrayLoad_len, ifNz_len] using eb2.seq hif2)
              have hiff : (∀ u : Fin n, u.val < z + 1 → u ∉ B → R u v = true → u = x ∨ u ∈ s.1) ↔
                          (∀ u : Fin n, u.val < z → u ∉ B → R u v = true → u = x ∨ u ∈ s.1) := by
                constructor
                · intro h u hu; exact h u (by omega)
                · intro h u hu huB hRuv
                  by_cases hlt : u.val < z
                  · exact h u hlt huB hRuv
                  · rw [show u = zf from Fin.ext (by dsimp [zf]; omega)]; exact Or.inr hzI
              exact ⟨mb3, 1 + (2 + (1 + (2 + (1 + 0 + 1)) + 1)), by omega, hif1, hmb3B,
                by rw [hmb3_eq _ (by omega) (by omega), h10, if_congr hiff rfl rfl],
                fun a _ _ h3 h4 => hmb3_eq a h3 h4⟩
            · have hc_th3 := hc_if3.ifZero_then
              have heq := hoare_eq (P := P) (base := base + 1 + 1 + 3 + 2 + 2 + 0 + 2 + 1 + 2 + 2 + 0) (n := n)
                (dst := rT12) (rA := rL1) (rB := rI) (t1 := rT8) (t2 := rT13) (A := z) (Bv := x.val) (m0 := mb3)
                (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide)
              rcases heq (by simpa [Stmt.len, Nat.add_assoc] using hc_th3.seq_left) mb3
                ⟨hmb3B, by rw [hmb3_eq _ (by omega) (by omega), hmZ],
                 by rw [hmb3_eq _ (by omega) (by omega), hmL1],
                 by rw [hmb3_eq _ (by omega) (by omega), hmI'], fun _ => rfl⟩ with
                ⟨mb4, t_eq, ht_eq, eb4, hmb4B, hmb4Z, hmb4Res, hmb4Fr⟩
              have hmb4_eq : ∀ a, a ≠ rT8 → a ≠ rT12 → a ≠ rT13 → mb4 a = m a := fun a h1 h2 h3 => by
                rw [hmb4Fr a h2 h1 h3, hmb3_eq a h2 h3]
              have hc_if4 := hc_th3.seq_right
              by_cases hzx : z = x.val
              · have hif4 := Exec.ifZero_false (B := valBound n) (m := mb4) (m' := mb4)
                  (by simpa [stmtEq, Stmt.seqs, Stmt.len, Nat.add_assoc] using hc_if4)
                  (by omega) (by omega) (by simp [Stmt.len]; omega) (by simp [hmb4Res, hzx]) (hmb4B _) hmb4Z Exec.nop
                have hif3 := Exec.ifZero_true (B := valBound n) (m := mb3) hc_if3
                  (by omega) (by simp [stmtEq, Stmt.seqs, Stmt.len]; omega) (by simp [mb3, hzI])
                  (by simpa only [Stmt.seqs, Stmt.len, arrayLoad_len] using eb4.seq hif4)
                have hif2 := Exec.ifZero_false (B := valBound n) (m := mb2) (m' := mb4) hc_if2
                  (by omega) (by omega) (by simp [stmtEq, Stmt.seqs, Stmt.len]; omega) (by simp [mb2, hRzv]) (hmb2B _) hmb4Z
                  (by simpa only [Stmt.seqs, Stmt.len, arrayLoad_len] using eb3.seq hif3)
                have hif1 := Exec.ifZero_true (B := valBound n) (m := mb1) hc_if1
                  (by omega) (by simp [stmtEq, Stmt.seqs, Stmt.len]; omega) (by simp [mb1, hzB])
                  (by simpa only [Stmt.seqs, Stmt.len, arrayLoad_len, ifNz_len] using eb2.seq hif2)
                have hiff : (∀ u : Fin n, u.val < z + 1 → u ∉ B → R u v = true → u = x ∨ u ∈ s.1) ↔
                            (∀ u : Fin n, u.val < z → u ∉ B → R u v = true → u = x ∨ u ∈ s.1) := by
                  constructor
                  · intro h u hu; exact h u (by omega)
                  · intro h u hu huB hRuv
                    by_cases hlt : u.val < z
                    · exact h u hlt huB hRuv
                    · exact Or.inl (Fin.ext (by omega))
                exact ⟨mb4, 1 + (2 + (1 + (2 + (1 + (t_eq + (1 + 0 + 1)))) + 1)), by omega, hif1, hmb4B,
                  by rw [hmb4_eq _ (by omega) (by omega) (by omega), h10, if_congr hiff rfl rfl],
                  fun a h1 _ h3 h4 => hmb4_eq a h1 h3 h4⟩
              · have e_c0 := Exec.const (P := P) (B := valBound n) (m := mb4)
                  (by simpa [stmtEq, Stmt.seqs, Stmt.len, Nat.add_assoc] using hc_if4.ifZero_then) (by omega) (by omega)
                have hif4 := Exec.ifZero_true (B := valBound n) (m := mb4)
                  (by simpa [stmtEq, Stmt.seqs, Stmt.len, Nat.add_assoc] using hc_if4)
                  (by omega) (by simp [Stmt.len]; omega) (by simp [hmb4Res, hzx]) e_c0
                let mb5 := Function.update mb4 rT10 0
                have hmb5B : MemB n mb5 := memB_update hmb4B (by omega)
                have hmb5Z : mb5 rZ = 0 := by dsimp only [mb5]; rw [Function.update_of_ne (by omega), hmb4Z]
                have hif3 := Exec.ifZero_true (B := valBound n) (m := mb3) hc_if3
                  (by omega) (by simp [stmtEq, Stmt.seqs, Stmt.len]; omega) (by simp [mb3, hzI])
                  (by simpa only [Stmt.seqs, Stmt.len, arrayLoad_len] using eb4.seq hif4)
                have hif2 := Exec.ifZero_false (B := valBound n) (m := mb2) (m' := mb5) hc_if2
                  (by omega) (by omega) (by simp [stmtEq, Stmt.seqs, Stmt.len]; omega) (by simp [mb2, hRzv]) (hmb2B _) hmb5Z
                  (by simpa only [Stmt.seqs, Stmt.len, arrayLoad_len] using eb3.seq hif3)
                have hif1 := Exec.ifZero_true (B := valBound n) (m := mb1) hc_if1
                  (by omega) (by simp [stmtEq, Stmt.seqs, Stmt.len]; omega) (by simp [mb1, hzB])
                  (by simpa only [Stmt.seqs, Stmt.len, arrayLoad_len, ifNz_len] using eb2.seq hif2)
                have hnot_all : ¬(∀ u : Fin n, u.val < z + 1 → u ∉ B → R u v = true → u = x ∨ u ∈ s.1) := fun h => by
                  rcases h zf (by dsimp [zf]; omega) hzB hRzv with heqx | hin
                  · exact hzx (congrArg Fin.val heqx)
                  · exact hzI hin
                exact ⟨mb5, 1 + (2 + (1 + (2 + (1 + (t_eq + (1 + 1)))) + 1)), by omega, hif1, hmb5B,
                  by rw [if_neg hnot_all]; simp [mb5],
                  fun a h1 h2 h3 h4 => by dsimp only [mb5]; rw [Function.update_of_ne h2, hmb4_eq a h1 h3 h4]⟩
          · have hRzvf : R zf v = false := Bool.eq_false_iff.2 hRzv
            have hif2 := Exec.ifZero_true (B := valBound n) (m := mb2) hc_if2
              (by omega) (by simp [stmtEq, Stmt.seqs, Stmt.len]; omega) (by simp [mb2, hRzvf]) Exec.nop
            have hif1 := Exec.ifZero_true (B := valBound n) (m := mb1) hc_if1
              (by omega) (by simp [stmtEq, Stmt.seqs, Stmt.len]; omega) (by simp [mb1, hzB])
              (by simpa only [Stmt.seqs, Stmt.len, arrayLoad_len, ifNz_len] using eb2.seq hif2)
            have hiff : (∀ u : Fin n, u.val < z + 1 → u ∉ B → R u v = true → u = x ∨ u ∈ s.1) ↔
                        (∀ u : Fin n, u.val < z → u ∉ B → R u v = true → u = x ∨ u ∈ s.1) := by
              constructor
              · intro h u hu; exact h u (by omega)
              · intro h u hu huB hRuv
                by_cases hlt : u.val < z
                · exact h u hlt huB hRuv
                · rw [show u = zf from Fin.ext (by dsimp [zf]; omega), hRzvf] at hRuv; cases hRuv
            exact ⟨mb2, 1 + (2 + (1 + 0)), by omega, hif1, hmb2B,
              by rw [hmb2_eq _ (by omega) (by omega), h10, if_congr hiff rfl rfl],
              fun a _ _ h3 h4 => hmb2_eq a h3 h4⟩
      rcases hbr with ⟨m_br, t_br, ht_br, e_br, hmbrB, hmbr10, hmbrFr⟩
      have hmbr11 : m_br rT11 = baseR n + z * n := by rw [hmbrFr _ (by omega) (by omega) (by omega) (by omega), h11]
      have hmbrN : m_br rN = n := by rw [hmbrFr _ (by omega) (by omega) (by omega) (by omega), hmN]
      have e_add := Exec.add (P := P) (B := valBound n) (m := m_br) hcb.seq_right.seq_right
        (by omega) (by omega) (by omega) (by rw [hmbr11]; omega) (by rw [hmbrN]; omega)
      rw [hmbr11, hmbrN] at e_add
      let m_end := Function.update m_br rT11 (baseR n + z * n + n)
      have hmendB : MemB n m_end := memB_update hmbrB (by omega)
      exact ⟨m_end, 2 + (t_br + 1), by omega,
        by simpa only [Stmt.seqs, Stmt.len, arrayLoad_len] using eb1.seq (e_br.seq e_add),
        ⟨hmendB, by simp only [m_end, Function.update_self]; ring,
         by dsimp only [m_end]; rw [Function.update_of_ne (by omega), hmbr10],
         fun a h1 h2 h3 h4 h5 h6 h7 => by dsimp only [m_end]; rw [Function.update_of_ne h5, hmbrFr a h3 h4 h6 h7, hfr a h1 h2 h3 h4 h5 h6 h7]⟩,
        by dsimp only [m_end]; rw [Function.update_of_ne (by omega), hmbrFr _ (by omega) (by omega) (by omega) (by omega), hmL1],
        by dsimp only [m_end]; rw [Function.update_of_ne (by omega), hmbrFr _ (by omega) (by omega) (by omega) (by omega), hmL1R],
        by dsimp only [m_end]; rw [Function.update_of_ne (by omega), hmbrFr _ (by omega) (by omega) (by omega) (by omega), hmZ],
        by dsimp only [m_end]; rw [Function.update_of_ne (by omega), hmbrFr _ (by omega) (by omega) (by omega) (by omega), hm1]⟩)
  rcases hfor (by simpa [Stmt.seqs, Stmt.len, Nat.add_assoc] using hc.seq_right.seq_right) m2
    ⟨⟨hm2B, by simp [m2], by simp [m2, m1],
      fun a _ _ _ h4 h5 _ _ => by dsimp only [m2, m1]; rw [Function.update_of_ne h5, Function.update_of_ne h4, hm0 a]⟩,
     by simp [m2, m1, hSt.rN_eq], by simp [m2, m1, hSt.rZ_eq], by simp [m2, m1, hSt.r1_eq]⟩ with
    ⟨m_end, t_for, ht_for, e_for, ⟨hmendB, _, hmend10, hmendFr⟩, _, _, _, _⟩
  have ht_bound : n * (24 + 4) = 28 * n := by ring
  exact ⟨m_end, 1 + (1 + t_for), by omega,
    by simpa [coreRelInnerZStmt, Stmt.seqs, Stmt.len, Nat.add_assoc] using e1.seq (e2.seq e_for),
    staticInv_frame hSt hmendB
      (fun r hr => by rw [hmendFr r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega), ← hm0])
      (fun a h1 _ => by rw [hmendFr a (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega), ← hm0]),
    by simpa [Fin.isLt] using hmend10, hmendFr⟩

/-- Outer `v`-loop of `progCoreSteps`: increments `tmpKey[n + g[v]]` for each newly released `v ∈ B`. -/
private lemma hoare_coreRelLoop {P : List Instr} {base n : ℕ}
    {R : Fin n → Fin n → Bool} {B : Finset (Fin n)} {g : Fin n → Option (Fin n)}
    {s : DPState n} {x : Fin n} {stateAddr : ℕ} {m0 : ℕ → ℕ}
    (hbl : base + 70 ≤ valBound n)
    (hsa_ge : 64 ≤ stateAddr) (hsa_le : stateAddr + (2 * n + 1) ≤ valBound n)
    (hsa_disj : stateAddr + (2 * n + 1) ≤ baseKey n ∨ baseKey n + (2 * n + 1) ≤ stateAddr)
    (hq_bound : ∀ c, (s.2 c).val + newlyRelPrefix R B g s.1 x n c ≤ n) :
    Hoare P base (valBound n) coreRelLoopStmt
      (fun m => StaticInv n R B m ∧ PatEnc g m ∧ m rI = x.val ∧
        m rT7 = baseR n + x.val * n ∧ m rStateKey = stateAddr ∧
        (∀ l < 2 * n + 1, m (stateAddr + l) = stateKey s l) ∧
        (∀ c < n + 1, m (baseKey n + n + c) = (s.2 (optOfNat n c)).val) ∧
        ∀ a, m a = m0 a)
      (fun m => StaticInv n R B m ∧ PatEnc g m ∧
        (∀ c < n + 1, m (baseKey n + n + c) =
          (s.2 (optOfNat n c)).val + newlyRelPrefix R B g s.1 x n (optOfNat n c)) ∧
        (∀ a, a ≠ rL0 → a ≠ rL0Rem → a ≠ rL1 → a ≠ rL1Rem →
          a ≠ rT8 → a ≠ rT9 → a ≠ rT10 → a ≠ rT11 → a ≠ rT12 → a ≠ rT13 →
          (a < baseKey n + n ∨ baseKey n + (2 * n + 1) ≤ a) → m a = m0 a))
      (28 * n * n + 32 * n + 4) := by
  have hB1000 := valBound_ge_1000 n
  have hrN : rN = 0 := rfl; have hrZ : rZ = 1 := rfl; have hr1 : r1 = 2 := rfl
  have hrBB : rBaseB = 9 := rfl; have hrBG : rBaseG = 12 := rfl; have hrBK : rBaseKey = 15 := rfl
  have hrSK : rStateKey = 27 := rfl; have hrI : rI = 30 := rfl
  have hrT7 : rT7 = 43 := rfl; have hrT8 : rT8 = 44 := rfl; have hrT9 : rT9 = 45 := rfl
  have hrT10 : rT10 = 46 := rfl; have hrT11 : rT11 = 47 := rfl; have hrT12 : rT12 = 48 := rfl; have hrT13 : rT13 = 49 := rfl
  have hrL0 : rL0 = 50 := rfl; have hrL0Rem : rL0Rem = 51 := rfl
  have hrL1 : rL1 = 52 := rfl; have hrL1Rem : rL1Rem = 53 := rfl; have hr2N : r2N = 54 := rfl
  have hn_le : n ≤ valBound n := by have := valBound_ge_heapBase n; unfold heapBase at this; omega
  have hbb_ge : 64 ≤ baseB n := by unfold baseB; omega
  have hbg_ge : 64 ≤ baseG n := by unfold baseG; omega
  have hbr_ge : 64 ≤ baseR n := by unfold baseR; omega
  have hbk_ge : 64 ≤ baseKey n := by unfold baseKey; omega
  have hbk_le : baseKey n + (2 * n + 1) ≤ valBound n := by
    have := valBound_ge_heapBase n; unfold baseKey heapBase at *; omega
  have hfor := Hoare.forRange (P := P) (base := base) (rZ := rZ) (r1 := r1)
    (idx := rL0) (rem := rL0Rem) (lim := rN) (B := valBound n) (N := n) (stepCap := 28 * n + 28)
    (body := .seqs [
      .arrayLoad rT8 rBaseB rL0 rT9,
      .ifNz rZ rT8
        (.seqs [
          .arrayLoad rT8 rT7 rL0 rT9,
          .ifNz rZ rT8
            (.seqs [
              coreRelInnerZStmt,
              .ifNz rZ rT10
                (.seqs [
                  .arrayLoad rT11 rBaseG rL0 rT12,
                  .add rT12 rBaseKey rN,
                  .add rT12 rT12 rT11,
                  .load rT13 rT12,
                  .inc r1 rT13,
                  .store rT12 rT13
                ])
                .nop
            ])
            .nop
        ])
        .nop
    ])
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hn_le
    (by simp [coreRelInnerZStmt_len, Stmt.seqs, Stmt.len]; omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Inv := fun k m => StaticInv n R B m ∧ PatEnc g m ∧ m rI = x.val ∧
      m rT7 = baseR n + x.val * n ∧ m rStateKey = stateAddr ∧
      (∀ l < 2 * n + 1, m (stateAddr + l) = stateKey s l) ∧
      (∀ c < n + 1, m (baseKey n + n + c) =
        (s.2 (optOfNat n c)).val + newlyRelPrefix R B g s.1 x k (optOfNat n c)) ∧
      (∀ a, a ≠ rL0 → a ≠ rL0Rem → a ≠ rL1 → a ≠ rL1Rem →
        a ≠ rT8 → a ≠ rT9 → a ≠ rT10 → a ≠ rT11 → a ≠ rT12 → a ≠ rT13 →
        (a < baseKey n + n ∨ baseKey n + (2 * n + 1) ≤ a) → m a = m0 a))
    (hInv_init := fun m ⟨hSt, hPat, hI, h7, hSK, hsk, hq, hfr⟩ _ _ _ => by
      have hmB' : MemB n (Function.update (Function.update m rL0 0) rL0Rem n) :=
        memB_update (memB_update hSt.memB (by omega)) hn_le
      have hheq : ∀ a, a ≠ rL0 → a ≠ rL0Rem → Function.update (Function.update m rL0 0) rL0Rem n a = m a :=
        fun a h1 h2 => by rw [Function.update_of_ne h2, Function.update_of_ne h1]
      exact ⟨staticInv_frame hSt hmB' (fun r hr => hheq r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega))
          (fun a h1 _ => hheq a (by unfold baseR at h1; omega) (by unfold baseR at h1; omega)),
        fun u => by rw [hheq _ (by omega) (by omega)]; exact hPat u,
        by rw [hheq _ (by omega) (by omega), hI],
        by rw [hheq _ (by omega) (by omega), h7],
        by rw [hheq _ (by omega) (by omega), hSK],
        fun l hl => by rw [hheq _ (by omega) (by omega), hsk l hl],
        fun c hc => by rw [hheq _ (by omega) (by omega), hq c hc],
        fun a h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hout => by rw [hheq a h1 h2, hfr a h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hout]⟩)
    (hInv_step := fun k hk m ⟨hSt, hPat, hI, h7, hSK, hsk, hq, hfr⟩ _ _ _ _ => by
      have hmB' : MemB n (Function.update (Function.update m rL0 (k + 1)) rL0Rem (n - k - 1)) :=
        memB_update (memB_update hSt.memB (by omega)) (by omega)
      have hheq : ∀ a, a ≠ rL0 → a ≠ rL0Rem → Function.update (Function.update m rL0 (k + 1)) rL0Rem (n - k - 1) a = m a :=
        fun a h1 h2 => by rw [Function.update_of_ne h2, Function.update_of_ne h1]
      exact ⟨staticInv_frame hSt hmB' (fun r hr => hheq r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega))
          (fun a h1 _ => hheq a (by unfold baseR at h1; omega) (by unfold baseR at h1; omega)),
        fun u => by rw [hheq _ (by omega) (by omega)]; exact hPat u,
        by rw [hheq _ (by omega) (by omega), hI],
        by rw [hheq _ (by omega) (by omega), h7],
        by rw [hheq _ (by omega) (by omega), hSK],
        fun l hl => by rw [hheq _ (by omega) (by omega), hsk l hl],
        fun c hc => by rw [hheq _ (by omega) (by omega), hq c hc],
        fun a h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hout => by rw [hheq a h1 h2, hfr a h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hout]⟩)
    (hbody := fun v hv hcb m ⟨⟨hSt, hPat, hI, h7, hSK, hsk, hq, hfr⟩, hmL0, hmL0R, hmZ, hm1⟩ => by
      simp only [Stmt.seqs] at hcb
      let vf : Fin n := ⟨v, hv⟩
      have hbb_le : baseB n + v ≤ valBound n := by have := baseB_add_n_le n; omega
      have eb1 := Exec.arrayLoad (P := P) (B := valBound n) (m := m) hcb.seq_left
        (by omega) (by omega) (by omega) (by omega) (by rw [hSt.rBB_eq]; have := baseB_add_n_le n; omega)
        (by rw [hmL0]; omega) (by rw [hSt.rBB_eq, hmL0]; exact hbb_le) (hSt.memB _) (by rw [hSt.rBB_eq, hmL0]; omega)
      rw [hSt.rBB_eq, hmL0, hSt.B_ind vf] at eb1
      let mb1 := Function.update (Function.update m rT9 (baseB n + v)) rT8 (if vf ∈ B then 1 else 0)
      have hmb1B : MemB n mb1 := memB_update (memB_update hSt.memB hbb_le) (by split_ifs <;> omega)
      have hmb1_eq : ∀ a, a ≠ rT8 → a ≠ rT9 → mb1 a = m a := fun a h1 h2 => by
        dsimp only [mb1]; rw [Function.update_of_ne h1, Function.update_of_ne h2]
      have hc_if1 := hcb.seq_right
      by_cases hvB : vf ∈ B
      · have hc_th1 := hc_if1.ifZero_else
        have hrxv_lt : x.val * n + v < n * n := by
          calc x.val * n + v < x.val * n + n := by omega
          _ = (x.val + 1) * n := by ring
          _ ≤ n * n := Nat.mul_le_mul_right n (by omega)
        have hrxv_le : baseR n + x.val * n + v ≤ valBound n := by have := baseR_add_nn_le n; omega
        have eb2 := Exec.arrayLoad (P := P) (B := valBound n) (m := mb1) hc_th1.seq_left
          (by omega) (by omega) (by omega) (by omega) (by rw [hmb1_eq _ (by omega) (by omega), h7]; omega)
          (by rw [hmb1_eq _ (by omega) (by omega), hmL0]; omega)
          (by rw [hmb1_eq _ (by omega) (by omega), hmb1_eq _ (by omega) (by omega), h7, hmL0]; exact hrxv_le)
          (hmb1B _) (by rw [hmb1_eq _ (by omega) (by omega), hmb1_eq _ (by omega) (by omega), h7, hmL0]; omega)
        rw [hmb1_eq rT7 (by omega) (by omega), hmb1_eq rL0 (by omega) (by omega), h7, hmL0,
            hmb1_eq (baseR n + x.val * n + v) (by omega) (by omega), hSt.R_mat x vf] at eb2
        let mb2 := Function.update (Function.update mb1 rT9 (baseR n + x.val * n + v)) rT8 (if R x vf then 1 else 0)
        have hmb2B : MemB n mb2 := memB_update (memB_update hmb1B hrxv_le) (by split_ifs <;> omega)
        have hmb2_eq : ∀ a, a ≠ rT8 → a ≠ rT9 → mb2 a = m a := fun a h1 h2 => by
          dsimp only [mb2]; rw [Function.update_of_ne h1, Function.update_of_ne h2, hmb1_eq a h1 h2]
        have hc_if2 := hc_th1.seq_right
        by_cases hRxv : R x vf = true
        · have hc_th2 := hc_if2.ifZero_else
          have hSt2 : StaticInv n R B mb2 := staticInv_frame hSt hmb2B
            (fun r hr => hmb2_eq r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega))
            (fun a h1 _ => hmb2_eq a (by unfold baseR at h1; omega) (by unfold baseR at h1; omega))
          -- Inner z-loop
          have hiz := hoare_coreRelInnerZ (P := P) (base := base + 3 + 2 + 1 + 2 + 1) (n := n)
            (R := R) (B := B) (s := s) (x := x) (v := vf) (stateAddr := stateAddr) (m0 := mb2)
            (by omega) hsa_ge hsa_le
          rcases hiz (by simpa [Stmt.len, Nat.add_assoc] using hc_th2.seq_left) mb2
            ⟨hSt2, by rw [hmb2_eq _ (by omega) (by omega), hI], by rw [hmb2_eq _ (by omega) (by omega), hmL0],
             by rw [hmb2_eq _ (by omega) (by omega), hSK],
             fun l hl => by rw [hmb2_eq _ (by omega) (by omega), hsk l hl], fun _ => rfl⟩ with
            ⟨mb3, t_iz, ht_iz, eb3, hSt3, hmb3_10, hmb3Fr⟩
          have hmb3_eq : ∀ a, a ≠ rL1 → a ≠ rL1Rem → a ≠ rT8 → a ≠ rT9 → a ≠ rT10 → a ≠ rT11 → a ≠ rT12 → a ≠ rT13 →
              mb3 a = m a := fun a h1 h2 h3 h4 h5 h6 h7 h8 => by rw [hmb3Fr a h1 h2 h3 h5 h6 h7 h8, hmb2_eq a h3 h4]
          have hc_if3 := hc_th2.seq_right
          by_cases hallz : ∀ z : Fin n, z ∉ B → R z vf = true → z = x ∨ z ∈ s.1
          · -- Newly released! Increment tmpKey[n + g[v]]
            have hc_th3 := hc_if3.ifZero_else
            let cg := match g vf with | none => n | some u => u.val
            have hcg_lt : cg < n + 1 := by
              change (match g vf with | none => n | some u => u.val) < n + 1
              cases g vf with | none => exact Nat.lt_succ_self n | some u => exact Nat.lt_succ_of_lt u.isLt
            have hopt_cg : optOfNat n cg = g vf := by
              cases hgv : g vf with
              | none => simp [cg, hgv, optOfNat]
              | some u => simp [cg, hgv, optOfNat, u.isLt]
            have hbg_le : baseG n + v ≤ valBound n := by have := baseG_add_n_le n; omega
            have hm3_L0 : mb3 rL0 = v := by rw [hmb3_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hmL0]
            have ec1 := Exec.arrayLoad (P := P) (B := valBound n) (m := mb3) hc_th3.seq_left
              (by omega) (by omega) (by omega) (by omega) (by rw [hSt3.rBG_eq]; have := baseG_add_n_le n; omega)
              (by rw [hm3_L0]; omega) (by rw [hSt3.rBG_eq, hm3_L0]; exact hbg_le) (hSt3.memB _) (by rw [hSt3.rBG_eq, hm3_L0]; omega)
            rw [hSt3.rBG_eq, hm3_L0, hmb3_eq (baseG n + v) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hPat vf] at ec1
            let mc1 := Function.update (Function.update mb3 rT12 (baseG n + v)) rT11 cg
            have hmc1B : MemB n mc1 := memB_update (memB_update hSt3.memB hbg_le) (by omega)
            have ec2 := Exec.add (P := P) (B := valBound n) (m := mc1) hc_th3.seq_right.seq_left
              (by omega) (by omega) (by omega) (by simp [mc1, hSt3.rBK_eq]; omega) (by simp [mc1, hSt3.rN_eq]; omega)
            rw [show mc1 rBaseKey = baseKey n by simp [mc1, hSt3.rBK_eq], show mc1 rN = n by simp [mc1, hSt3.rN_eq]] at ec2
            let mc2 := Function.update mc1 rT12 (baseKey n + n)
            have hmc2B : MemB n mc2 := memB_update hmc1B (by omega)
            have ec3 := Exec.add (P := P) (B := valBound n) (m := mc2) hc_th3.seq_right.seq_right.seq_left
              (by omega) (by omega) (by omega) (by simp [mc2]; omega) (by simp [mc2, mc1]; omega)
            rw [show mc2 rT12 = baseKey n + n by simp [mc2], show mc2 rT11 = cg by simp [mc2, mc1]] at ec3
            let mc3 := Function.update mc2 rT12 (baseKey n + n + cg)
            have hmc3B : MemB n mc3 := memB_update hmc2B (by omega)
            have hcur_val : mc3 (baseKey n + n + cg) = (s.2 (g vf)).val + newlyRelPrefix R B g s.1 x v (g vf) := by
              dsimp only [mc3, mc2, mc1]
              rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                  hmb3_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hq cg hcg_lt, hopt_cg]
            have hval_le : (s.2 (g vf)).val + newlyRelPrefix R B g s.1 x v (g vf) + 1 ≤ n := by
              have hmono : newlyRelPrefix R B g s.1 x (v + 1) (g vf) ≤ newlyRelPrefix R B g s.1 x n (g vf) := by
                unfold newlyRelPrefix; apply Finset.card_le_card; intro u hu; simp only [Finset.mem_filter] at hu ⊢; exact ⟨hu.1, by omega, hu.2.2⟩
              have hsucc := newlyRelPrefix_succ R B g s.1 x hv (g vf)
              have hcond : vf ∈ B ∧ g vf = g vf ∧ R x vf = true ∧ ∀ z : Fin n, z ∉ B → R z vf = true → z = x ∨ z ∈ s.1 := ⟨hvB, rfl, hRxv, hallz⟩
              rw [if_pos hcond] at hsucc
              have := hq_bound (g vf)
              omega
            have ec4 := Exec.load (P := P) (B := valBound n) (m := mc3) hc_th3.seq_right.seq_right.seq_right.seq_left
              (by omega) (by omega) (by simp [mc3]; omega) (by rw [show mc3 rT12 = baseKey n + n + cg by simp [mc3], hcur_val]; omega)
            rw [show mc3 rT12 = baseKey n + n + cg by simp [mc3], hcur_val] at ec4
            let mc4 := Function.update mc3 rT13 ((s.2 (g vf)).val + newlyRelPrefix R B g s.1 x v (g vf))
            have hmc4B : MemB n mc4 := memB_update hmc3B (by omega)
            have hc_c5 := hc_th3.seq_right.seq_right.seq_right.seq_right
            have ec5 := Exec.add (P := P) (B := valBound n) (m := mc4) (by simpa [Stmt.inc] using hc_c5.seq_left)
              (by omega) (by omega) (by omega) (by simp [mc4]; omega) (by simp [mc4, mc3, mc2, mc1, hSt3.r1_eq]; omega)
            rw [show mc4 rT13 = (s.2 (g vf)).val + newlyRelPrefix R B g s.1 x v (g vf) by simp [mc4],
                show mc4 r1 = 1 by simp [mc4, mc3, mc2, mc1, hSt3.r1_eq]] at ec5
            let mc5 := Function.update mc4 rT13 ((s.2 (g vf)).val + newlyRelPrefix R B g s.1 x v (g vf) + 1)
            have hmc5B : MemB n mc5 := memB_update hmc4B (by omega)
            have ec6 := Exec.store (P := P) (B := valBound n) (m := mc5) (by simpa [Stmt.inc] using hc_c5.seq_right)
              (by omega) (by omega) (by simp [mc5, mc4, mc3]; omega) (by simp [mc5]; omega)
            rw [show mc5 rT12 = baseKey n + n + cg by simp [mc5, mc4, mc3],
                show mc5 rT13 = (s.2 (g vf)).val + newlyRelPrefix R B g s.1 x v (g vf) + 1 by simp [mc5]] at ec6
            let m_end := Function.update mc5 (baseKey n + n + cg) ((s.2 (g vf)).val + newlyRelPrefix R B g s.1 x v (g vf) + 1)
            have hmendB : MemB n m_end := memB_update hmc5B (by omega)
            have hpres : ∀ a, a ≠ rL1 → a ≠ rL1Rem → a ≠ rT8 → a ≠ rT9 → a ≠ rT10 → a ≠ rT11 → a ≠ rT12 → a ≠ rT13 →
                a ≠ baseKey n + n + cg → m_end a = m a := fun a h1 h2 h3 h4 h5 h6 h7 h8 h9 => by
              dsimp only [m_end, mc5, mc4, mc3, mc2, mc1]
              rw [Function.update_of_ne h9, Function.update_of_ne h8, Function.update_of_ne h8, Function.update_of_ne h7,
                  Function.update_of_ne h7, Function.update_of_ne h6, Function.update_of_ne h7, hmb3_eq a h1 h2 h3 h4 h5 h6 h7 h8]
            have hif3 := Exec.ifZero_false (B := valBound n) (m := mb3) (m' := m_end) hc_if3
              (by omega) (by omega) (by simp [coreRelInnerZStmt_len, Stmt.inc, Stmt.len, arrayLoad_len]; omega)
              (by rw [hmb3_10, if_pos hallz]; omega) (hSt3.memB _)
              (by rw [hpres _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hmZ])
              (by simpa only [Stmt.seqs, Stmt.len, arrayLoad_len, inc_len] using ec1.seq (ec2.seq (ec3.seq (ec4.seq (ec5.seq ec6)))))
            have hif2 := Exec.ifZero_false (B := valBound n) (m := mb2) (m' := m_end) hc_if2
              (by omega) (by omega) (by simp [coreRelInnerZStmt_len, Stmt.inc, Stmt.len, arrayLoad_len]; omega)
              (by simp [mb2, hRxv]) (hmb2B _)
              (by rw [hpres _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hmZ])
              (by simpa only [Stmt.seqs, Stmt.len, arrayLoad_len, ifNz_len] using eb3.seq hif3)
            have hif1 := Exec.ifZero_false (B := valBound n) (m := mb1) (m' := m_end) hc_if1
              (by omega) (by omega) (by simp [coreRelInnerZStmt_len, Stmt.inc, Stmt.len, arrayLoad_len]; omega)
              (by simp [mb1, hvB]) (hmb1B _)
              (by rw [hpres _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hmZ])
              (by simpa only [Stmt.seqs, Stmt.len, arrayLoad_len, ifNz_len] using eb2.seq hif2)
            refine ⟨m_end, 2 + (1 + (2 + (1 + (t_iz + (1 + (2 + 1 + 1 + 1 + 1 + 1) + 1)) + 1)) + 1), by omega,
              by simpa only [Stmt.seqs, Stmt.len, arrayLoad_len, ifNz_len] using eb1.seq hif1,
              ⟨staticInv_frame hSt hmendB
                (fun r hr => hpres r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega))
                (fun a h1 h2 => hpres a (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseAct at h2; unfold baseKey; have : 2 * n * n = n * n + n * n := (by ring); omega)),
               fun u => by rw [hpres _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by unfold baseG baseKey; have := u.isLt; have : 2 * n * n = n * n + n * n := (by ring); omega)]; exact hPat u,
               by rw [hpres _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hI],
               by rw [hpres _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h7],
               by rw [hpres _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hSK],
               fun l hl => by rw [hpres _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by rcases hsa_disj with h | h <;> omega), hsk l hl],
               fun c hc => by
                 rw [newlyRelPrefix_succ R B g s.1 x hv (optOfNat n c)]
                 by_cases hceq : c = cg
                 · subst hceq
                   have hcond : (⟨v, hv⟩ : Fin n) ∈ B ∧ g ⟨v, hv⟩ = optOfNat n cg ∧ R x ⟨v, hv⟩ = true ∧ ∀ z : Fin n, z ∉ B → R z ⟨v, hv⟩ = true → z = x ∨ z ∈ s.1 :=
                     ⟨hvB, hopt_cg.symm, hRxv, hallz⟩
                   rw [if_pos hcond]
                   simp only [m_end, Function.update_self, hopt_cg]; omega
                 · have hne_opt : g ⟨v, hv⟩ ≠ optOfNat n c := fun h => hceq (optOfNat_inj hc hcg_lt (h.symm.trans hopt_cg.symm))
                   rw [if_neg (fun h => hne_opt h.2.1)]
                   rw [hpres _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hq c hc]
                   omega,
               fun a h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hout => by rw [hpres a h3 h4 h5 h6 h7 h8 h9 h10 (by omega), hfr a h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hout]⟩,
              by rw [hpres _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hmL0],
              by rw [hpres _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hmL0R],
              by rw [hpres _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hmZ],
              by rw [hpres _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hm1]⟩
          · -- Not newly released (`rT10 = 0`)
            have hif3 := Exec.ifZero_true (B := valBound n) (m := mb3) hc_if3
              (by omega) (by simp [coreRelInnerZStmt_len, Stmt.inc, Stmt.len, arrayLoad_len]; omega) (by rw [hmb3_10, if_neg hallz]) Exec.nop
            have hif2 := Exec.ifZero_false (B := valBound n) (m := mb2) (m' := mb3) hc_if2
              (by omega) (by omega) (by simp [coreRelInnerZStmt_len, Stmt.inc, Stmt.len, arrayLoad_len]; omega)
              (by simp [mb2, hRxv]) (hmb2B _) hSt3.rZ_eq
              (by simpa only [Stmt.seqs, Stmt.len, arrayLoad_len, ifNz_len] using eb3.seq hif3)
            have hif1 := Exec.ifZero_false (B := valBound n) (m := mb1) (m' := mb3) hc_if1
              (by omega) (by omega) (by simp [coreRelInnerZStmt_len, Stmt.inc, Stmt.len, arrayLoad_len]; omega)
              (by simp [mb1, hvB]) (hmb1B _) hSt3.rZ_eq
              (by simpa only [Stmt.seqs, Stmt.len, arrayLoad_len, ifNz_len] using eb2.seq hif2)
            refine ⟨mb3, 2 + (1 + (2 + (1 + (t_iz + (1 + 0)) + 1)) + 1), by omega,
              by simpa only [Stmt.seqs, Stmt.len, arrayLoad_len, ifNz_len] using eb1.seq hif1,
              ⟨hSt3, fun u => by rw [hmb3_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hPat u,
               by rw [hmb3_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hI],
               by rw [hmb3_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h7],
               by rw [hmb3_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hSK],
               fun l hl => by rw [hmb3_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hsk l hl],
               fun c hc => by
                 rw [newlyRelPrefix_succ R B g s.1 x hv (optOfNat n c), if_neg (fun h => hallz h.2.2.2),
                     hmb3_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hq c hc]; omega,
               fun a h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hout => by rw [hmb3_eq a h3 h4 h5 h6 h7 h8 h9 h10, hfr a h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hout]⟩,
              by rw [hmb3_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hmL0],
              by rw [hmb3_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hmL0R],
              hSt3.rZ_eq, hSt3.r1_eq⟩
        · -- R x vf = false
          have hRxvf : R x vf = false := Bool.eq_false_iff.2 hRxv
          have hif2 := Exec.ifZero_true (B := valBound n) (m := mb2) hc_if2
            (by omega) (by simp [coreRelInnerZStmt_len, Stmt.inc, Stmt.len, arrayLoad_len]; omega) (by simp [mb2, hRxvf]) Exec.nop
          have hif1 := Exec.ifZero_false (B := valBound n) (m := mb1) (m' := mb2) hc_if1
            (by omega) (by omega) (by simp [coreRelInnerZStmt_len, Stmt.inc, Stmt.len, arrayLoad_len]; omega)
            (by simp [mb1, hvB]) (hmb1B _) (by rw [hmb2_eq _ (by omega) (by omega), hmZ])
            (by simpa only [Stmt.seqs, Stmt.len, arrayLoad_len, ifNz_len] using eb2.seq hif2)
          refine ⟨mb2, 2 + (1 + (2 + (1 + 0)) + 1), by omega,
            by simpa only [Stmt.seqs, Stmt.len, arrayLoad_len, ifNz_len] using eb1.seq hif1,
            ⟨staticInv_frame hSt hmb2B (fun r hr => hmb2_eq r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega))
              (fun a h1 _ => hmb2_eq a (by unfold baseR at h1; omega) (by unfold baseR at h1; omega)),
             fun u => by rw [hmb2_eq _ (by omega) (by omega)]; exact hPat u,
             by rw [hmb2_eq _ (by omega) (by omega), hI], by rw [hmb2_eq _ (by omega) (by omega), h7],
             by rw [hmb2_eq _ (by omega) (by omega), hSK],
             fun l hl => by rw [hmb2_eq _ (by omega) (by omega), hsk l hl],
             fun c hc => by rw [newlyRelPrefix_succ R B g s.1 x hv (optOfNat n c), if_neg (fun h => hRxv h.2.2.1), hmb2_eq _ (by omega) (by omega), hq c hc]; omega,
             fun a h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hout => by rw [hmb2_eq a h5 h6, hfr a h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hout]⟩,
            by rw [hmb2_eq _ (by omega) (by omega), hmL0], by rw [hmb2_eq _ (by omega) (by omega), hmL0R],
            by rw [hmb2_eq _ (by omega) (by omega), hmZ], by rw [hmb2_eq _ (by omega) (by omega), hm1]⟩
      · -- vf ∉ B
        have hif1 := Exec.ifZero_true (B := valBound n) (m := mb1) hc_if1
          (by omega) (by simp [coreRelInnerZStmt_len, Stmt.inc, Stmt.len, arrayLoad_len]; omega) (by simp [mb1, hvB]) Exec.nop
        refine ⟨mb1, 2 + (1 + 0), by omega,
          by simpa only [Stmt.seqs, Stmt.len, arrayLoad_len, ifNz_len] using eb1.seq hif1,
          ⟨staticInv_frame hSt hmb1B (fun r hr => hmb1_eq r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega))
            (fun a h1 _ => hmb1_eq a (by unfold baseR at h1; omega) (by unfold baseR at h1; omega)),
           fun u => by rw [hmb1_eq _ (by omega) (by omega)]; exact hPat u,
           by rw [hmb1_eq _ (by omega) (by omega), hI], by rw [hmb1_eq _ (by omega) (by omega), h7],
           by rw [hmb1_eq _ (by omega) (by omega), hSK],
           fun l hl => by rw [hmb1_eq _ (by omega) (by omega), hsk l hl],
           fun c hc => by rw [newlyRelPrefix_succ R B g s.1 x hv (optOfNat n c), if_neg (fun h => hvB h.1), hmb1_eq _ (by omega) (by omega), hq c hc]; omega,
           fun a h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hout => by rw [hmb1_eq a h5 h6, hfr a h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hout]⟩,
          by rw [hmb1_eq _ (by omega) (by omega), hmL0], by rw [hmb1_eq _ (by omega) (by omega), hmL0R],
          by rw [hmb1_eq _ (by omega) (by omega), hmZ], by rw [hmb1_eq _ (by omega) (by omega), hm1]⟩)
  exact hfor.weaken
    (fun m ⟨hSt, hPat, hI, h7, hSK, hsk, hq, h0⟩ =>
      ⟨⟨hSt, hPat, hI, h7, hSK, hsk, fun c hc => by simpa [newlyRelPrefix_zero] using hq c hc,
        fun a _ _ _ _ _ _ _ _ _ _ _ => h0 a⟩, hSt.rN_eq, hSt.rZ_eq, hSt.r1_eq⟩)
    (fun m ⟨⟨hSt, hPat, _, _, _, _, hq, hfr⟩, _, _, _, _⟩ => ⟨hSt, hPat, hq, hfr⟩)
    (by have : n * (28 * n + 28 + 4) = 28 * n * n + 32 * n := by ring
        omega)

/-! ## Section 5: `hoare_coreSteps` -/

private lemma contains_seq3_assoc {P : List Instr} {base : ℕ} {a b c d : Stmt}
    (h : Contains P base (a.seq (b.seq (c.seq d)))) : Contains P base ((a.seq (b.seq c)).seq d) := by
  intro k hk
  have h1 := h k (by simp [Stmt.len] at hk ⊢; omega)
  simpa [Stmt.compile, Stmt.len, List.append_assoc, Nat.add_assoc] using h1

private lemma trieListInv_of_mem_eq {n heapStart nextKey tbl ks ao nd dep m m'}
    (hTL : TrieListInv n heapStart nextKey tbl ks ao nd dep m)
    (hHeap : m' rHeap = m rHeap) (hRoot : m' rTrieRoot = m rTrieRoot)
    (hHead : m' rNxtHead = m rNxtHead)
    (hmem : ∀ a, heapStart ≤ a → m' a = m a) :
    TrieListInv n heapStart nextKey tbl ks ao nd dep m' := {
  heapStart_ge := hTL.heapStart_ge
  heap_ge := by rw [hHeap]; exact hTL.heap_ge
  heap_le := by rw [hHeap]; exact hTL.heap_le
  keys_nodup := hTL.keys_nodup
  keys_iff := hTL.keys_iff
  root_mem := by rw [hRoot]; exact hTL.root_mem
  root_depth := by rw [hRoot]; exact hTL.root_depth
  nodes_bounds := fun p hp => by rw [hHeap]; exact hTL.nodes_bounds p hp
  nodes_disj := hTL.nodes_disj
  rec_bounds := fun u hu => by rw [hHeap]; exact hTL.rec_bounds u hu
  rec_disj := hTL.rec_disj
  rec_node_disj := hTL.rec_node_disj
  list_head := by have hlh := hTL.list_head; cases ks <;> simpa [hHead] using hlh
  list_links := fun idx hidx => by
    have := (hTL.rec_bounds ks[idx] (List.getElem_mem hidx)).1
    rw [hmem _ (by omega)]; exact hTL.list_links idx hidx
  rec_weight := fun u hu => by
    have := (hTL.rec_bounds u hu).1
    rw [hmem _ (by omega)]; exact hTL.rec_weight u hu
  rec_key := fun u hu l hl => by
    have := (hTL.rec_bounds u hu).1
    rw [hmem _ (by omega)]; exact hTL.rec_key u hu l hl
  trie_child := fun p hp hdp c hc => by
    have := (hTL.nodes_bounds p hp).1
    rw [hmem _ (by omega)]; exact hTL.trie_child p hp hdp c hc
  trie_inj := fun p₁ hp₁ p₂ hp₂ hd₁ hd₂ c₁ hc₁ c₂ hc₂ => by
    have := (hTL.nodes_bounds p₁ hp₁).1; have := (hTL.nodes_bounds p₂ hp₂).1
    rw [hmem _ (by omega), hmem _ (by omega)]
    exact hTL.trie_inj p₁ hp₁ p₂ hp₂ hd₁ hd₂ c₁ hc₁ c₂ hc₂
  trie_leaf := fun u => by
    rw [hRoot, ← hTL.trie_leaf u]
    exact trieWalk_congr _ fun j hj hnz => by
      rcases trieWalk_step_mem hTL (stateKey u) (fun l _ => stateKey_le u l) j (by omega) with h0 | ⟨hm, _⟩
      · exact absurd h0 hnz
      · have := (hTL.nodes_bounds _ hm).1; exact hmem _ (by omega)
}

private lemma coreStep_iff_eq_coreTarget {n : ℕ} {P : PartialOrder (Fin n)} {R : Fin n → Fin n → Bool}
    {B : Finset (Fin n)} {g : Fin n → Option (Fin n)} {hg : Compatible P B g}
    {s : DPState n} {x : Fin n}
    (hR : ∀ u v, R u v = true ↔ P.lt u v)
    (hs_ideal : IdealOn (patternOrder P B g hg) (core B) s.1)
    (hxB : x ∉ B) (hxI : x ∉ s.1)
    (hs_q : ∀ c, (s.2 c).val ≤ released P B g s.1 c)
    (hvalid : (∀ y : Fin n, y ∉ B → (patternOrder P B g hg).lt y x → y ∈ s.1) ∧
              ((∃ v ∈ B, P.lt v x) → (s.2 (some x)).val = 0))
    (t : DPState n) :
    CoreStep P B g hg x s t ↔ t = coreTarget hR hxB hxI hs_q := by
  rw [coreStep_iff_computable hs_ideal x]
  constructor
  · rintro ⟨_, _, ht1, _, _, ht2⟩
    apply Prod.ext ht1
    funext c; apply Fin.ext
    rw [ht2 c]; simp only [coreTarget, newlyRelPrefix_full hR]
  · rintro rfl
    refine ⟨hxB, hxI, rfl, hvalid.1, hvalid.2, fun c => ?_⟩
    simp only [coreTarget, newlyRelPrefix_full hR]

private lemma stateKey_coreTarget {n : ℕ} {P : PartialOrder (Fin n)} {R : Fin n → Fin n → Bool}
    {B : Finset (Fin n)} {g : Fin n → Option (Fin n)}
    {s : DPState n} {x : Fin n}
    (hR : ∀ u v, R u v = true ↔ P.lt u v)
    (hxB : x ∉ B) (hxI : x ∉ s.1)
    (hs_q : ∀ c, (s.2 c).val ≤ released P B g s.1 c) :
    (∀ l < n, stateKey (coreTarget hR hxB hxI hs_q) l =
      if l = x.val then 1 else stateKey s l) ∧
    (∀ c < n + 1, stateKey (coreTarget hR hxB hxI hs_q) (n + c) =
      (s.2 (optOfNat n c)).val + newlyRelPrefix R B g s.1 x n (optOfNat n c)) := by
  constructor
  · intro l hl
    unfold stateKey
    simp only [hl, ↓reduceDIte, coreTarget, Finset.mem_insert]
    by_cases hlx : l = x.val
    · have : (⟨l, hl⟩ : Fin n) = x := Fin.ext hlx
      simp [hlx, this]
    · have : (⟨l, hl⟩ : Fin n) ≠ x := fun h => hlx (congrArg Fin.val h)
      simp [hlx, this]
  · intro c hc
    rw [stateKey_n_add _ c hc]
    rfl

private lemma progTrieUpsert_len_55_cs : progTrieUpsert.len = 55 := by decide

private def coreStepBodyStmt : Stmt :=
  .seqs [
    .arrayLoad rT6 rBaseB rI rT7,
    .ifZero rZ rT6
      (.seqs [
        .arrayLoad rT6 rStateKey rI rT7,
        .ifZero rZ rT6
          (.seqs [
            .const rT6 1,
            .mov rZ rT7 rBaseQ,
            .forRange rZ r1 rL0 rL0Rem rN
              (.seqs [
                .arrayLoad rT8 rBaseB rL0 rT9,
                .ifZero rZ rT8
                  (.seqs [
                    .arrayLoad rT8 rT7 rI rT9,
                    .ifNz rZ rT8
                      (.seqs [
                        .arrayLoad rT8 rStateKey rL0 rT9,
                        .ifZero rZ rT8 (.const rT6 0) .nop
                      ])
                      .nop
                  ])
                  .nop,
                .add rT7 rT7 rN
              ]),
            coreUpperCheckStmt,
            .ifNz rZ rT6
              (.seqs [
                stmtCopyBlock rStateKey rBaseKey rKeyLen rJ rJRem rT8 rT9,
                .arrayStore rBaseKey rI r1 rT9,
                stmtMul rT7 rI rN rJ rJRem,
                .add rT7 rT7 rBaseR,
                coreRelLoopStmt,
                .mov rZ rAddW rWeight,
                progTrieUpsert
              ])
              .nop
          ])
          .nop
      ])
      .nop
  ]

private lemma coreStepBodyStmt_len : coreStepBodyStmt.len = 188 := by decide
private lemma progCoreSteps_len_eq : progCoreSteps.len = (Stmt.forRange rZ r1 rI rIRem rN coreStepBodyStmt).len := by decide
private lemma progCoreSteps_compile_eq (base : ℕ) :
    progCoreSteps.compile base = (Stmt.forRange rZ r1 rI rIRem rN coreStepBodyStmt).compile base := by
  simp only [progCoreSteps, coreStepBodyStmt, coreUpperCheckStmt, coreRelLoopStmt, coreRelInnerZStmt,
    Stmt.forRange, Stmt.ifNz, Stmt.mov, Stmt.inc, Stmt.dec, Stmt.seqs, Stmt.compile, Stmt.len,
    List.append_assoc, Nat.add_assoc]

set_option maxHeartbeats 2000000 in
/-- Hoare triple for `progCoreSteps`: adds `w * coreSumPrefix P B g hg s n t` to the trie table. -/
theorem hoare_coreSteps {P_prog : List Instr} {base n : ℕ}
    {P : PartialOrder (Fin n)} {R : Fin n → Fin n → Bool}
    {B : Finset (Fin n)} {g : Fin n → Option (Fin n)} {hg : Compatible P B g}
    {s : DPState n} {w stateAddr heapStart maxKeys : ℕ}
    {tbl₀ : DPState n → ℕ} {m0 : ℕ → ℕ}
    (hR : ∀ u v, R u v = true ↔ P.lt u v)
    (hbl : base + 210 ≤ valBound n)
    (hs_ideal : IdealOn (patternOrder P B g hg) (core B) s.1)
    (hs_q : ∀ c, (s.2 c).val ≤ released P B g s.1 c)
    (hw_pos : 0 < w)
    (hsa_ge : 64 ≤ stateAddr) (hsa_le : stateAddr + (2 * n + 1) ≤ valBound n)
    (hsa_disj : stateAddr + (2 * n + 1) ≤ baseKey n ∨ baseKey n + (2 * n + 1) ≤ stateAddr)
    (hsa_heap : stateAddr + (2 * n + 1) ≤ heapStart)
    (hkeys_cap : ∀ k ≤ n, ∀ ks : List (DPState n), ks.Nodup →
      (∀ t, t ∈ ks ↔ 0 < tbl₀ t + w * coreSumPrefix P B g hg s k t) → ks.length ≤ maxKeys)
    (hval_cap : ∀ k ≤ n, ∀ t, tbl₀ t + w * coreSumPrefix P B g hg s k t ≤ valBound n)
    (hheap_cap : heapStart + (n + 1) + (maxKeys + 1) * (2 * n * (n + 1) + (2 * n + 3)) ≤ valBound n) :
    Hoare P_prog base (valBound n) progCoreSteps
      (fun m => StaticInv n R B m ∧ PatEnc g m ∧ QMatEnc (boolClosure (augAdj R B g)) m ∧
        (∃ ks ao nd dep, TrieListInv n heapStart 0 tbl₀ ks ao nd dep m) ∧
        m rWeight = w ∧ m rStateKey = stateAddr ∧
        (∀ l < 2 * n + 1, m (stateAddr + l) = stateKey s l) ∧
        (∀ a, m a = m0 a))
      (fun m => StaticInv n R B m ∧ PatEnc g m ∧ QMatEnc (boolClosure (augAdj R B g)) m ∧
        (∃ ks ao nd dep, TrieListInv n heapStart 0
          (fun t => tbl₀ t + w * coreSumPrefix P B g hg s n t) ks ao nd dep m) ∧
        m rWeight = w ∧ m rStateKey = stateAddr ∧
        (∀ l < 2 * n + 1, m (stateAddr + l) = stateKey s l) ∧
        TransFrame n heapStart m0 m)
      (n * (44 * n * n + 200 * n + 160) + 10) := by
  have hrN : rN = 0 := rfl; have hrZ : rZ = 1 := rfl; have hr1 : r1 = 2 := rfl
  have hrNp1 : rNp1 = 4 := rfl; have hrKeyLen : rKeyLen = 5 := rfl
  have hrBaseR : rBaseR = 8 := rfl; have hrBaseB : rBaseB = 9 := rfl
  have hrBaseG : rBaseG = 12 := rfl; have hrBaseQ : rBaseQ = 14 := rfl
  have hrBaseKey : rBaseKey = 15 := rfl; have hrHeap : rHeap = 17 := rfl
  have hrNxt : rNxtHead = 23 := rfl; have hrRoot : rTrieRoot = 24 := rfl
  have hrW : rWeight = 26 := rfl; have hrSK : rStateKey = 27 := rfl; have hrAddW : rAddW = 28 := rfl
  have hrI : rI = 30 := rfl; have hrIRem : rIRem = 31 := rfl
  have hrJ : rJ = 32 := rfl; have hrJRem : rJRem = 33 := rfl
  have hrT6 : rT6 = 42 := rfl; have hrT7 : rT7 = 43 := rfl; have hrT8 : rT8 = 44 := rfl; have hrT9 : rT9 = 45 := rfl
  have hrT10 : rT10 = 46 := rfl; have hrT11 : rT11 = 47 := rfl; have hrT12 : rT12 = 48 := rfl; have hrT13 : rT13 = 49 := rfl
  have hrL0 : rL0 = 50 := rfl; have hrL0Rem : rL0Rem = 51 := rfl
  have hrL1 : rL1 = 52 := rfl; have hrL1Rem : rL1Rem = 53 := rfl
  have hr2N : r2N = 54 := rfl
  have hn_le : n ≤ valBound n := by have := valBound_ge_heapBase n; unfold heapBase at this; omega
  have hbk_ge : 64 ≤ baseKey n := by unfold baseKey; omega
  have hbk_lt : baseKey n + (2 * n + 1) ≤ heapBase n := by unfold baseKey heapBase; omega
  have hbg64 : 64 ≤ baseG n := by unfold baseG; omega
  have hbq64 : 64 ≤ baseQ n := by unfold baseQ; omega
  have hfor := Hoare.forRange (P := P_prog) (base := base) (rZ := rZ) (r1 := r1)
    (idx := rI) (rem := rIRem) (lim := rN) (B := valBound n) (N := n)
    (stepCap := 44 * n * n + 200 * n + 156)
    (body := coreStepBodyStmt)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hn_le
    (by rw [coreStepBodyStmt_len]; omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Inv := fun k m => StaticInv n R B m ∧ PatEnc g m ∧ QMatEnc (boolClosure (augAdj R B g)) m ∧
      (∃ ks ao nd dep, TrieListInv n heapStart 0
        (fun t => tbl₀ t + w * coreSumPrefix P B g hg s k t) ks ao nd dep m) ∧
      m rWeight = w ∧ m rStateKey = stateAddr ∧
      (∀ l < 2 * n + 1, m (stateAddr + l) = stateKey s l) ∧
      TransFrame n heapStart m0 m)
    (hInv_init := fun m ⟨hSt, hPat, hQ, ⟨ks, ao, nd, dep, hTL⟩, hmW, hmSK, hsk, hfr⟩ _ _ _ => by
      have hhs64 : 64 ≤ heapStart := le_trans (heapBase_ge n) hTL.heapStart_ge
      have hmB' : MemB n (Function.update (Function.update m rI 0) rIRem n) :=
        memB_update (memB_update hSt.memB (by omega)) hn_le
      have hheq : ∀ a, a ≠ rI → a ≠ rIRem → Function.update (Function.update m rI 0) rIRem n a = m a :=
        fun a h1 h2 => by rw [Function.update_of_ne h2, Function.update_of_ne h1]
      have hfr_step : TransFrame n heapStart m (Function.update (Function.update m rI 0) rIRem n) :=
        ⟨fun r _ _ _ => hheq r (by omega) (by omega),
         fun r _ => hheq r (by omega) (by omega),
         fun a h1 _ _ => hheq a (by omega) (by omega)⟩
      exact ⟨staticInv_of_transFrame hSt hTL.heapStart_ge hmB' hfr_step,
        fun u => by rw [hheq _ (by unfold baseG; omega) (by unfold baseG; omega)]; exact hPat u,
        fun u v => by rw [hheq _ (by unfold baseQ; omega) (by unfold baseQ; omega)]; exact hQ u v,
        ⟨ks, ao, nd, dep, trieListInv_of_mem_eq hTL (hheq _ (by omega) (by omega))
          (hheq _ (by omega) (by omega)) (hheq _ (by omega) (by omega)) (fun a ha => hheq a (by omega) (by omega))⟩,
        by rw [hheq _ (by omega) (by omega), hmW],
        by rw [hheq _ (by omega) (by omega), hmSK],
        fun l hl => by rw [hheq _ (by omega) (by omega), hsk l hl],
        transFrame_trans hfr hfr_step⟩)
    (hInv_step := fun k hk m ⟨hSt, hPat, hQ, ⟨ks, ao, nd, dep, hTL⟩, hmW, hmSK, hsk, hfr⟩ _ _ _ _ => by
      have hhs64 : 64 ≤ heapStart := le_trans (heapBase_ge n) hTL.heapStart_ge
      have hmB' : MemB n (Function.update (Function.update m rI (k + 1)) rIRem (n - k - 1)) :=
        memB_update (memB_update hSt.memB (by omega)) (by omega)
      have hheq : ∀ a, a ≠ rI → a ≠ rIRem → Function.update (Function.update m rI (k + 1)) rIRem (n - k - 1) a = m a :=
        fun a h1 h2 => by rw [Function.update_of_ne h2, Function.update_of_ne h1]
      have hfr_step : TransFrame n heapStart m (Function.update (Function.update m rI (k + 1)) rIRem (n - k - 1)) :=
        ⟨fun r _ _ _ => hheq r (by omega) (by omega),
         fun r _ => hheq r (by omega) (by omega),
         fun a h1 _ _ => hheq a (by omega) (by omega)⟩
      exact ⟨staticInv_of_transFrame hSt hTL.heapStart_ge hmB' hfr_step,
        fun u => by rw [hheq _ (by unfold baseG; omega) (by unfold baseG; omega)]; exact hPat u,
        fun u v => by rw [hheq _ (by unfold baseQ; omega) (by unfold baseQ; omega)]; exact hQ u v,
        ⟨ks, ao, nd, dep, trieListInv_of_mem_eq hTL (hheq _ (by omega) (by omega))
          (hheq _ (by omega) (by omega)) (hheq _ (by omega) (by omega)) (fun a ha => hheq a (by omega) (by omega))⟩,
        by rw [hheq _ (by omega) (by omega), hmW],
        by rw [hheq _ (by omega) (by omega), hmSK],
        fun l hl => by rw [hheq _ (by omega) (by omega), hsk l hl],
        transFrame_trans hfr hfr_step⟩)
    (hbody := fun x hx hc_body m ⟨⟨hSt, hPat, hQ, ⟨ks, ao, nd, dep, hTL⟩, hmW, hmSK, hsk, hfr⟩, hmI, hmIR, hmZ, hm1⟩ => by
      simp only [coreStepBodyStmt, Stmt.seqs] at hc_body
      have hhs64 : 64 ≤ heapStart := le_trans (heapBase_ge n) hTL.heapStart_ge
      have hhs_le : heapStart ≤ valBound n := by omega
      have hks_le : ks.length ≤ maxKeys := hkeys_cap x (by omega) ks hTL.keys_nodup hTL.keys_iff
      have hheap_cap_ks : heapStart + (n + 1) + (ks.length + 1) * (2 * n * (n + 1) + (2 * n + 3)) ≤ valBound n := by
        have := Nat.mul_le_mul_right (2 * n * (n + 1) + (2 * n + 3)) (Nat.add_le_add_right hks_le 1)
        omega
      let xf : Fin n := ⟨x, hx⟩
      have hbb_le : baseB n + x ≤ valBound n := by have := baseB_add_n_le n; omega
      -- Step 1: arrayLoad rT6 rBaseB rI rT7
      have e1 := Exec.arrayLoad (P := P_prog) (B := valBound n) (m := m) hc_body.seq_left
        (by omega) (by omega) (by omega) (by omega) (by rw [hSt.rBB_eq]; have := baseB_add_n_le n; omega)
        (by rw [hmI]; omega) (by rw [hSt.rBB_eq, hmI]; exact hbb_le) (hSt.memB _) (by rw [hSt.rBB_eq, hmI]; unfold baseB; omega)
      rw [hSt.rBB_eq, hmI, hSt.B_ind xf] at e1
      let m1 := Function.update (Function.update m rT7 (baseB n + x)) rT6 (if xf ∈ B then 1 else 0)
      have hm1B : MemB n m1 := memB_update (memB_update hSt.memB hbb_le) (by split_ifs <;> omega)
      have hm1_eq : ∀ a, a ≠ rT6 → a ≠ rT7 → m1 a = m a := fun a h1 h2 => by
        dsimp only [m1]; rw [Function.update_of_ne h1, Function.update_of_ne h2]
      have hfr1 : TransFrame n heapStart m m1 :=
        ⟨fun r _ _ _ => hm1_eq r (by omega) (by omega), fun r _ => hm1_eq r (by omega) (by omega),
         fun a h1 _ _ => hm1_eq a (by omega) (by omega)⟩
      have hc_if1 := hc_body.seq_right
      by_cases hxB : xf ∈ B
      · -- xf ∈ B: skip outer ifZero (ifZero_false, else = nop)
        have hif1 := Exec.ifZero_false (B := valBound n) (m := m1) (m' := m1) hc_if1
          (by omega) (by omega)
          (by simp [coreUpperCheckStmt_len, coreRelLoopStmt_len, stmtCopyBlock, stmtMul, progTrieUpsert_len_55_cs, Stmt.seqs, Stmt.len]; omega)
          (by simp [m1, hxB]) (hm1B _) (by rw [hm1_eq _ (by omega) (by omega), hmZ]) Exec.nop
        have htbl_eq : (fun t => tbl₀ t + w * coreSumPrefix P B g hg s (x + 1) t) =
            (fun t => tbl₀ t + w * coreSumPrefix P B g hg s x t) := by
          funext t; rw [coreSumPrefix_succ P B g hg s hx t,
            if_neg (fun h => by rw [coreStep_iff_computable hs_ideal] at h; exact h.1 hxB)]; simp
        refine ⟨m1, 2 + (1 + 0 + 1), by omega,
          by simpa only [coreStepBodyStmt, Stmt.seqs, Stmt.len, arrayLoad_len] using e1.seq hif1,
          ⟨staticInv_of_transFrame hSt hTL.heapStart_ge hm1B hfr1,
           fun u => by rw [hm1_eq _ (by omega) (by omega)]; exact hPat u,
           fun u v => by rw [hm1_eq _ (by omega) (by omega)]; exact hQ u v,
           ⟨ks, ao, nd, dep, htbl_eq ▸ trieListInv_of_mem_eq hTL (hm1_eq _ (by omega) (by omega))
             (hm1_eq _ (by omega) (by omega)) (hm1_eq _ (by omega) (by omega)) (fun a ha => hm1_eq a (by omega) (by omega))⟩,
           by rw [hm1_eq _ (by omega) (by omega), hmW],
           by rw [hm1_eq _ (by omega) (by omega), hmSK],
           fun l hl => by rw [hm1_eq _ (by omega) (by omega), hsk l hl],
           transFrame_trans hfr hfr1⟩,
          by rw [hm1_eq _ (by omega) (by omega), hmI], by rw [hm1_eq _ (by omega) (by omega), hmIR],
          by rw [hm1_eq _ (by omega) (by omega), hmZ], by rw [hm1_eq _ (by omega) (by omega), hm1]⟩
      · -- xf ∉ B: enter outer ifZero (ifZero_true)
        have hc_th1 := hc_if1.ifZero_then
        -- Step 2: arrayLoad rT6 rStateKey rI rT7
        have e2 := Exec.arrayLoad (P := P_prog) (B := valBound n) (m := m1) hc_th1.seq_left
          (by omega) (by omega) (by omega) (by omega) (by rw [hm1_eq _ (by omega) (by omega), hmSK]; omega)
          (by rw [hm1_eq _ (by omega) (by omega), hmI]; omega)
          (by rw [hm1_eq _ (by omega) (by omega), hmSK, hm1_eq _ (by omega) (by omega), hmI]; omega)
          (hm1B _) (by rw [hm1_eq _ (by omega) (by omega), hmSK, hm1_eq _ (by omega) (by omega), hmI]; omega)
        have hm1_skx : m1 (stateAddr + x) = if xf ∈ s.1 then 1 else 0 := by
          rw [hm1_eq _ (by omega) (by omega), hsk x (by omega)]; unfold stateKey; simp [hx, xf]
        rw [hm1_eq rStateKey (by omega) (by omega), hmSK, hm1_eq rI (by omega) (by omega), hmI, hm1_skx] at e2
        let m2 := Function.update (Function.update m1 rT7 (stateAddr + x)) rT6 (if xf ∈ s.1 then 1 else 0)
        have hm2B : MemB n m2 := memB_update (memB_update hm1B (by omega)) (by split_ifs <;> omega)
        have hm2_eq : ∀ a, a ≠ rT6 → a ≠ rT7 → m2 a = m a := fun a h1 h2 => by
          dsimp only [m2]; rw [Function.update_of_ne h1, Function.update_of_ne h2, hm1_eq a h1 h2]
        have hfr2 : TransFrame n heapStart m m2 :=
          ⟨fun r _ _ _ => hm2_eq r (by omega) (by omega), fun r _ => hm2_eq r (by omega) (by omega),
           fun a h1 _ _ => hm2_eq a (by omega) (by omega)⟩
        have hc_if2 := hc_th1.seq_right
        by_cases hxI : xf ∈ s.1
        · -- xf ∈ s.1: skip inner ifZero
          have hif2 := Exec.ifZero_false (B := valBound n) (m := m2) (m' := m2) hc_if2
            (by omega) (by omega)
            (by simp [coreUpperCheckStmt_len, coreRelLoopStmt_len, stmtCopyBlock, stmtMul, progTrieUpsert_len_55_cs, Stmt.seqs, Stmt.len]; omega)
            (by simp [m2, hxI]) (hm2B _) (by rw [hm2_eq _ (by omega) (by omega), hmZ]) Exec.nop
          have hif1 := Exec.ifZero_true (B := valBound n) (m := m1) hc_if1
            (by omega)
            (by simp [coreUpperCheckStmt_len, coreRelLoopStmt_len, stmtCopyBlock, stmtMul, progTrieUpsert_len_55_cs, Stmt.seqs, Stmt.len]; omega)
            (by simp [m1, hxB]) (by simpa only [Stmt.seqs, Stmt.len, arrayLoad_len] using e2.seq hif2)
          have htbl_eq : (fun t => tbl₀ t + w * coreSumPrefix P B g hg s (x + 1) t) =
              (fun t => tbl₀ t + w * coreSumPrefix P B g hg s x t) := by
            funext t; rw [coreSumPrefix_succ P B g hg s hx t,
              if_neg (fun h => by rw [coreStep_iff_computable hs_ideal] at h; exact h.2.1 hxI)]; simp
          refine ⟨m2, 2 + (1 + (2 + (1 + 0 + 1))), by omega,
            by simpa only [coreStepBodyStmt, Stmt.seqs, Stmt.len, arrayLoad_len] using e1.seq hif1,
            ⟨staticInv_of_transFrame hSt hTL.heapStart_ge hm2B hfr2,
             fun u => by rw [hm2_eq _ (by omega) (by omega)]; exact hPat u,
             fun u v => by rw [hm2_eq _ (by omega) (by omega)]; exact hQ u v,
             ⟨ks, ao, nd, dep, htbl_eq ▸ trieListInv_of_mem_eq hTL (hm2_eq _ (by omega) (by omega))
               (hm2_eq _ (by omega) (by omega)) (hm2_eq _ (by omega) (by omega)) (fun a ha => hm2_eq a (by omega) (by omega))⟩,
             by rw [hm2_eq _ (by omega) (by omega), hmW],
             by rw [hm2_eq _ (by omega) (by omega), hmSK],
             fun l hl => by rw [hm2_eq _ (by omega) (by omega), hsk l hl],
             transFrame_trans hfr hfr2⟩,
            by rw [hm2_eq _ (by omega) (by omega), hmI], by rw [hm2_eq _ (by omega) (by omega), hmIR],
            by rw [hm2_eq _ (by omega) (by omega), hmZ], by rw [hm2_eq _ (by omega) (by omega), hm1]⟩
        · -- xf ∉ B and xf ∉ s.1: run coreIdealCheck, coreUpperCheck, and if valid construct target & upsert
          have hc_th2 := hc_if2.ifZero_then
          -- Reassociate hc_th2 into coreIdealCheckStmt.seq (coreUpperCheckStmt.seq ifNz)
          have hc_reassoc := contains_seq3_assoc hc_th2
          have hc_ic : Contains P_prog (base + 11) coreIdealCheckStmt := by
            simpa [coreIdealCheckStmt, Stmt.seqs, Stmt.len, Nat.add_assoc] using hc_reassoc.seq_left
          have hc_rest1 := hc_reassoc.seq_right
          have hSt2 : StaticInv n R B m2 := staticInv_of_transFrame hSt hTL.heapStart_ge hm2B hfr2
          -- Step 3: coreIdealCheckStmt
          have hic := hoare_coreIdealCheck (P := P_prog) (base := base + 11)
            (n := n) (R := R) (B := B) (Q := boolClosure (augAdj R B g)) (s := s) (x := xf)
            (stateAddr := stateAddr) (m0 := m2) (by omega) hsa_ge hsa_le
          rcases hic hc_ic m2 ⟨hSt2, fun u v => by rw [hm2_eq _ (by omega) (by omega)]; exact hQ u v,
            by rw [hm2_eq _ (by omega) (by omega), hmI], by rw [hm2_eq _ (by omega) (by omega), hmSK],
            fun l hl => by rw [hm2_eq _ (by omega) (by omega), hsk l hl], fun _ => rfl⟩ with
            ⟨m3, t_ic, ht_ic, e_ic, hSt3, _, hm3_6, hm3Fr⟩
          have hm3_eq : ∀ a, a ≠ rL0 → a ≠ rL0Rem → a ≠ rT6 → a ≠ rT7 → a ≠ rT8 → a ≠ rT9 → m3 a = m a :=
            fun a h1 h2 h3 h4 h5 h6 => by rw [hm3Fr a h1 h2 h3 h4 h5 h6, hm2_eq a h3 h4]
          -- Step 4: coreUpperCheckStmt
          have hc_uc : Contains P_prog (base + 33) coreUpperCheckStmt := by
            simpa [coreIdealCheckStmt, coreIdealCheckStmt_len, Stmt.seqs, Stmt.len, Nat.add_assoc] using hc_rest1.seq_left
          let P_ideal : Prop := ∀ y : Fin n, y ∉ B → (patternOrder P B g hg).lt y xf → y ∈ s.1
          have hP_ideal_iff : (∀ y : Fin n, y ∉ B → boolClosure (augAdj R B g) y xf = true → y ∈ s.1) ↔ P_ideal := by
            constructor <;> intro h y hyB hlt
            · exact h y hyB ((patternOrder_lt_iff_boolClosure hR B g hg y xf).mp hlt)
            · exact h y hyB ((patternOrder_lt_iff_boolClosure hR B g hg y xf).mpr hlt)
          let ok_ideal : Bool := decide P_ideal
          have hm3_6' : m3 rT6 = if ok_ideal then 1 else 0 := by
            rw [hm3_6, if_congr hP_ideal_iff rfl rfl]; simp [ok_ideal]
          have huc := hoare_coreUpperCheck (P := P_prog) (base := base + 33)
            (n := n) (R := R) (B := B) (s := s) (x := xf) (stateAddr := stateAddr)
            (ok := ok_ideal) (m0 := m3) (by omega) hsa_ge hsa_le
          rcases huc hc_uc m3 ⟨hSt3, by rw [hm3_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hmI],
            by rw [hm3_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hmSK],
            hm3_6',
            fun l hl => by rw [hm3_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hsk l hl],
            fun _ => rfl⟩ with
            ⟨m4, t_uc, ht_uc, e_uc, hSt4, hm4_6_raw, hm4Fr⟩
          have hm4_6 : m4 rT6 = if P_ideal ∧ ((∃ v ∈ B, P.lt v xf) → (s.2 (some xf)).val = 0) then 1 else 0 := by
            rw [hm4_6_raw]
            have hiff : (ok_ideal = true ∧ ((∃ v ∈ B, R v xf = true) → (s.2 (some xf)).val = 0)) ↔
                (P_ideal ∧ ((∃ v ∈ B, P.lt v xf) → (s.2 (some xf)).val = 0)) := by
              simp [ok_ideal, hR]
            exact if_congr hiff rfl rfl
          have hm4_eq : ∀ a, a ≠ rL0 → a ≠ rL0Rem → a ≠ rT6 → a ≠ rT7 → a ≠ rT8 → a ≠ rT9 → m4 a = m a :=
            fun a h1 h2 h3 h4 h5 h6 => by rw [hm4Fr a h1 h2 h3 h4 h5 h6, hm3_eq a h1 h2 h3 h4 h5 h6]
          have hfr4 : TransFrame n heapStart m m4 :=
            ⟨fun r _ _ _ => hm4_eq r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
             fun r _ => hm4_eq r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
             fun a h1 _ _ => hm4_eq a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩
          have hc_if3 := hc_rest1.seq_right
          by_cases hvalid : P_ideal ∧ ((∃ v ∈ B, P.lt v xf) → (s.2 (some xf)).val = 0)
          · -- Valid core transition! Construct target key and upsert!
            have hc_th3 := hc_if3.ifZero_else
            -- Step 5a: stmtCopyBlock rStateKey rBaseKey rKeyLen rJ rJRem rT8 rT9
            have hcb := hoare_copyBlock (P := P_prog) (base := base + 58) (n := n)
              (srcReg := rStateKey) (dstReg := rBaseKey) (lenReg := rKeyLen)
              (idx := rJ) (rem := rJRem) (tVal := rT8) (tAddr := rT9)
              (N := 2 * n + 1) (srcAddr := stateAddr) (dstAddr := baseKey n) (m0 := m4)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide)
              hsa_ge hbk_ge hsa_le (by have := valBound_ge_heapBase n; omega) hsa_disj
            rcases hcb (by simpa [coreIdealCheckStmt, coreIdealCheckStmt_len, coreUpperCheckStmt_len, Stmt.seqs, Stmt.len, Nat.add_assoc] using hc_th3.seq_left) m4
              ⟨hSt4.memB, hSt4.rZ_eq, hSt4.r1_eq,
               by rw [hm4_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hmSK],
               hSt4.rBK_eq, hSt4.rKL_eq, fun _ => rfl⟩ with
              ⟨m5, t_cb, ht_cb, e_cb, hm5B, _, _, _, _, _, hm5_dst, hm5Fr⟩
            have hm5_eq : ∀ a, a ≠ rJ → a ≠ rJRem → a ≠ rL0 → a ≠ rL0Rem → a ≠ rT6 → a ≠ rT7 → a ≠ rT8 → a ≠ rT9 →
                ¬(baseKey n ≤ a ∧ a < baseKey n + (2 * n + 1)) → m5 a = m a := fun a h1 h2 h3 h4 h5 h6 h7 h8 hout => by
              rw [hm5Fr a h1 h2 h7 h8 (by omega), hm4_eq a h3 h4 h5 h6 h7 h8]
            -- Step 5b: arrayStore rBaseKey rI r1 rT9
            have hbk_vb : baseKey n + (2 * n + 1) ≤ valBound n := by have := valBound_ge_heapBase n; omega
            have e_st := Exec.arrayStore (P := P_prog) (B := valBound n) (m := m5) hc_th3.seq_right.seq_left
              (by omega) (by omega) (by omega) (by omega) (by omega)
              (by rw [hm5_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hSt.rBK_eq]; omega)
              (by rw [hm5_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hmI]; omega)
              (by rw [hm5_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hSt.r1_eq]; omega)
              (by rw [hm5_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hSt.rBK_eq,
                      hm5_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hmI]; omega)
            rw [show m5 rBaseKey = baseKey n by rw [hm5_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hSt.rBK_eq],
                show m5 rI = x by rw [hm5_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hmI],
                show m5 r1 = 1 by rw [hm5_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hSt.r1_eq]] at e_st
            let m6 := Function.update (Function.update m5 rT9 (baseKey n + x)) (baseKey n + x) 1
            have hm6B : MemB n m6 := memB_update (memB_update hm5B (by omega)) (by omega)
            have hm6_eq : ∀ a, a ≠ rJ → a ≠ rJRem → a ≠ rL0 → a ≠ rL0Rem → a ≠ rT6 → a ≠ rT7 → a ≠ rT8 → a ≠ rT9 →
                ¬(baseKey n ≤ a ∧ a < baseKey n + (2 * n + 1)) → m6 a = m a := fun a h1 h2 h3 h4 h5 h6 h7 h8 hout => by
              dsimp only [m6]; rw [Function.update_of_ne (by omega), Function.update_of_ne h8, hm5_eq a h1 h2 h3 h4 h5 h6 h7 h8 hout]
            -- Step 5c: stmtMul rT7 rI rN rJ rJRem
            have hmul := hoare_mul (P := P_prog) (base := base + 70) (n := n)
              (dst := rT7) (a := rI) (b := rN) (idx := rJ) (rem := rJRem) (A := x) (Bv := n) (m0 := m6)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by omega) hn_le
              (by have : x * n ≤ n * n := Nat.mul_le_mul_right n (by omega); have := baseR_add_nn_le n; unfold baseR at this; omega)
            rcases hmul (by simpa [coreIdealCheckStmt, coreIdealCheckStmt_len, coreUpperCheckStmt_len, stmtCopyBlock, Stmt.seqs, Stmt.len, Nat.add_assoc] using hc_th3.seq_right.seq_right.seq_left) m6
              ⟨hm6B, by rw [hm6_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hmZ],
               by rw [hm6_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hm1],
               by rw [hm6_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hmI],
               by rw [hm6_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hSt.rN_eq],
               fun _ => rfl⟩ with
              ⟨m7, t_mul, ht_mul, e_mul, hm7B, _, _, hm7_7, hm7Fr⟩
            -- Step 5d: add rT7 rT7 rBaseR
            have hxn_le : x * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
            have e_add := Exec.add (P := P_prog) (B := valBound n) (m := m7) hc_th3.seq_right.seq_right.seq_right.seq_left
              (by omega) (by omega) (by omega) (by rw [hm7_7]; have := baseR_add_nn_le n; unfold baseR at this; omega)
              (by rw [hm7Fr _ (by omega) (by omega) (by omega), hm6_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hSt.rBR_eq]; have := baseR_add_nn_le n; omega)
            rw [hm7_7, show m7 rBaseR = baseR n by rw [hm7Fr _ (by omega) (by omega) (by omega), hm6_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hSt.rBR_eq]] at e_add
            let m8 := Function.update m7 rT7 (x * n + baseR n)
            have hm8B : MemB n m8 := memB_update hm7B (by have := baseR_add_nn_le n; omega)
            have hm8_eq : ∀ a, a ≠ rJ → a ≠ rJRem → a ≠ rL0 → a ≠ rL0Rem → a ≠ rT6 → a ≠ rT7 → a ≠ rT8 → a ≠ rT9 →
                ¬(baseKey n ≤ a ∧ a < baseKey n + (2 * n + 1)) → m8 a = m a := fun a h1 h2 h3 h4 h5 h6 h7 h8 hout => by
              dsimp only [m8]; rw [Function.update_of_ne h6, hm7Fr a h6 h1 h2, hm6_eq a h1 h2 h3 h4 h5 h6 h7 h8 hout]
            have hm8_I : ∀ l < n, m8 (baseKey n + l) = if l = x then 1 else stateKey s l := fun l hl => by
              dsimp only [m8]; rw [Function.update_of_ne (by omega), hm7Fr _ (by omega) (by omega) (by omega)]
              dsimp only [m6]
              by_cases hlx : l = x
              · subst hlx; simp
              · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm5_dst l (by omega),
                    hm4_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hsk l (by omega)]
                simp [hlx]
            have hm8_q : ∀ c < n + 1, m8 (baseKey n + n + c) = (s.2 (optOfNat n c)).val := fun c hc => by
              dsimp only [m8]; rw [Function.update_of_ne (by omega), hm7Fr _ (by omega) (by omega) (by omega)]
              dsimp only [m6]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                show baseKey n + n + c = baseKey n + (n + c) by omega, hm5_dst (n + c) (by omega),
                hm4_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hsk (n + c) (by omega),
                stateKey_n_add s c hc]
            have hSt8 : StaticInv n R B m8 := staticInv_frame hSt hm8B
              (fun r hr => hm8_eq r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega))
              (fun a h1 h2 => hm8_eq a (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseAct at h2; unfold baseKey; have : 2 * n * n = n * n + n * n := (by ring); omega))
            -- Step 5e: coreRelLoopStmt
            have hq_bound : ∀ c, (s.2 c).val + newlyRelPrefix R B g s.1 xf n c ≤ n := fun c =>
              Nat.lt_succ_iff.mp (coreTarget_q_lt hR hxB hxI hs_q c)
            have hrl := hoare_coreRelLoop (P := P_prog) (base := base + 79)
              (n := n) (R := R) (B := B) (g := g) (s := s) (x := xf) (stateAddr := stateAddr) (m0 := m8)
              (by omega) hsa_ge hsa_le hsa_disj hq_bound
            have hc_rest5 := hc_th3.seq_right.seq_right.seq_right.seq_right
            rcases hrl (by simpa [coreIdealCheckStmt, coreIdealCheckStmt_len, coreUpperCheckStmt_len, stmtCopyBlock, stmtMul, Stmt.seqs, Stmt.len, Nat.add_assoc] using hc_rest5.seq_left) m8
              ⟨hSt8, fun u => by rw [hm8_eq _ (by unfold baseG; omega) (by unfold baseG; omega) (by unfold baseG; omega) (by unfold baseG; omega) (by unfold baseG; omega) (by unfold baseG; omega) (by unfold baseG; omega) (by unfold baseG; omega) (by unfold baseG baseKey; have := u.isLt; have : 2 * n * n = n * n + n * n := (by ring); omega)]; exact hPat u,
               by rw [hm8_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hmI],
               by simp only [m8, Function.update_self, xf]; omega,
               by rw [hm8_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hmSK],
               fun l hl => by rw [hm8_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by rcases hsa_disj with h | h <;> omega), hsk l hl],
               hm8_q, fun _ => rfl⟩ with
              ⟨m9, t_rl, ht_rl, e_rl, hSt9, _, hm9_q, hm9Fr⟩
            -- Step 5f: mov rZ rAddW rWeight
            have hm9_W : m9 rWeight = w := by
              rw [hm9Fr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
                  hm8_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hmW]
            have e_mov := Exec.mov (P := P_prog) (B := valBound n) (m := m9) hc_rest5.seq_right.seq_left
              (by omega) (by omega) (by omega) hSt9.rZ_eq (by rw [hm9_W, ← hmW]; exact hSt.memB rWeight)
            rw [hm9_W] at e_mov
            let m10 := Function.update m9 rAddW w
            have hm10B : MemB n m10 := memB_update hSt9.memB (by rw [← hmW]; exact hSt.memB rWeight)
            have hm10_eq : ∀ a, a ≠ rAddW → a ≠ rJ → a ≠ rJRem → a ≠ rL0 → a ≠ rL0Rem → a ≠ rL1 → a ≠ rL1Rem →
                a ≠ rT6 → a ≠ rT7 → a ≠ rT8 → a ≠ rT9 → a ≠ rT10 → a ≠ rT11 → a ≠ rT12 → a ≠ rT13 →
                ¬(baseKey n ≤ a ∧ a < baseKey n + (2 * n + 1)) → m10 a = m a :=
              fun a h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hout => by
                dsimp only [m10]; rw [Function.update_of_ne h0,
                  hm9Fr a h3 h4 h5 h6 h9 h10 h11 h12 h13 h14 (by omega),
                  hm8_eq a h1 h2 h3 h4 h7 h8 h9 h10 hout]
            have hfr10 : TransFrame n heapStart m m10 :=
              ⟨fun r _ _ _ => hm10_eq r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
               fun r _ => hm10_eq r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
               fun a h1 h2 hout => hm10_eq a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩
            -- Step 5g: progTrieUpsert with target = coreTarget hR hxB hxI hs_q
            let tx := coreTarget hR hxB hxI hs_q
            have hkey_m10 : ∀ l < 2 * n + 1, m10 (baseKey n + l) = stateKey tx l := fun l hl => by
              have ⟨hskI, hskQ⟩ := stateKey_coreTarget hR hxB hxI hs_q
              by_cases hln : l < n
              · rw [hskI l hln]
                dsimp only [m10]; rw [Function.update_of_ne (by omega),
                  hm9Fr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
                  hm8_I l hln]
              · have hcn : l - n < n + 1 := by omega
                have hl_eq : l = n + (l - n) := by omega
                rw [hl_eq, hskQ (l - n) hcn, show baseKey n + (n + (l - n)) = baseKey n + n + (l - n) by omega]
                dsimp only [m10]; rw [Function.update_of_ne (by omega), hm9_q (l - n) hcn]
            have htbl_step : ∀ t, tbl₀ t + w * coreSumPrefix P B g hg s (x + 1) t =
                (tbl₀ t + w * coreSumPrefix P B g hg s x t) + if t = tx then w else 0 := fun t => by
              rw [coreSumPrefix_succ P B g hg s hx t,
                  if_congr (coreStep_iff_eq_coreTarget hR hs_ideal hxB hxI hs_q hvalid t) rfl rfl]
              split_ifs <;> ring
            have hval_tx : (tbl₀ tx + w * coreSumPrefix P B g hg s x tx) + w ≤ valBound n := by
              have := hval_cap (x + 1) (by omega) tx
              rw [htbl_step tx, if_pos rfl] at this; exact this
            have hTL10 : TrieListInv n heapStart 0 (fun t => tbl₀ t + w * coreSumPrefix P B g hg s x t) ks ao nd dep m10 :=
              trieListInv_of_mem_eq hTL
                (hm10_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                (hm10_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                (hm10_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                (fun a ha => hm10_eq a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by have := hTL.heapStart_ge; omega))
            have hSt10 : StaticInv n R B m10 := staticInv_of_transFrame hSt hTL.heapStart_ge hm10B hfr10
            have hup := hoare_trieUpsert (P := P_prog)
              (base := base + 135)
              (n := n) (heapStart := heapStart) (R := R) (B := B)
              (tbl := fun t => tbl₀ t + w * coreSumPrefix P B g hg s x t)
              (keys := ks) (addrOf := ao) (nodes := nd) (nodeDepth := dep) (t := tx) (w := w) (m0 := m10)
              (by omega) hw_pos hval_tx hheap_cap_ks
            rcases hup (by simpa [coreIdealCheckStmt, coreIdealCheckStmt_len, coreUpperCheckStmt_len, coreRelLoopStmt_len, stmtCopyBlock, stmtMul, Stmt.mov, Stmt.seqs, Stmt.len, Nat.add_assoc] using hc_rest5.seq_right.seq_right) m10
              ⟨hSt10, hTL10, by simp [m10], hkey_m10, fun _ => rfl⟩ with
              ⟨m11, t_up, ht_up, e_up, hSt11, ks', ao', nd', dep', _, hTL', hupFr⟩
            have hfr_up : TransFrame n heapStart m10 m11 := transFrame_of_upsertFrame hupFr
            have hfr_tot : TransFrame n heapStart m m11 := transFrame_trans hfr10 hfr_up
            have htbl_eq : Function.update (fun t => tbl₀ t + w * coreSumPrefix P B g hg s x t) tx
                (tbl₀ tx + w * coreSumPrefix P B g hg s x tx + w) =
                (fun t => tbl₀ t + w * coreSumPrefix P B g hg s (x + 1) t) := by
              funext t; rw [htbl_step t]; by_cases ht : t = tx <;> simp [ht]
            -- Compose all Execs
            have e_valid := e_cb.seq (e_st.seq (e_mul.seq (e_add.seq (e_rl.seq (e_mov.seq e_up)))))
            have hif3 := Exec.ifZero_false (B := valBound n) (m := m4) (m' := m11) hc_if3
              (by omega) (by omega)
              (by simp [coreIdealCheckStmt, coreIdealCheckStmt_len, coreUpperCheckStmt_len, coreRelLoopStmt_len, stmtCopyBlock, stmtMul, progTrieUpsert_len_55_cs, Stmt.mov, Stmt.seqs, Stmt.len]; omega)
              (by rw [hm4_6, if_pos hvalid]; omega) (hSt4.memB _) hSt11.rZ_eq
              (by convert e_valid using 1
                  · simp [coreUpperCheckStmt_len, forRange_len, Stmt.seqs, Stmt.len, arrayLoad_len, mov_len, ifNz_len]
                  · simp [Stmt.seqs, Stmt.len, arrayStore_len, mov_len])
            have e_inner := e_ic.seq (e_uc.seq hif3)
            have hif2 := Exec.ifZero_true (B := valBound n) (m := m2) hc_if2
              (by omega)
              (by simp [coreIdealCheckStmt, coreIdealCheckStmt_len, coreUpperCheckStmt_len, coreRelLoopStmt_len, stmtCopyBlock, stmtMul, progTrieUpsert_len_55_cs, Stmt.mov, Stmt.seqs, Stmt.len]; omega)
              (by simp [m2, hxI])
              (by simpa only [coreIdealCheckStmt, coreIdealCheckStmt_len, Stmt.seqs, Stmt.len, arrayLoad_len, ifNz_len, Nat.add_assoc] using e_inner)
            have hif1 := Exec.ifZero_true (B := valBound n) (m := m1) hc_if1
              (by omega)
              (by simp [coreIdealCheckStmt, coreIdealCheckStmt_len, coreUpperCheckStmt_len, coreRelLoopStmt_len, stmtCopyBlock, stmtMul, progTrieUpsert_len_55_cs, Stmt.mov, Stmt.seqs, Stmt.len]; omega)
              (by simp [m1, hxB]) (by simpa only [Stmt.seqs, Stmt.len, arrayLoad_len] using e2.seq hif2)
            have ht_tot : 2 + (1 + (2 + (1 + (t_ic + (t_uc + (1 + (t_cb + (2 + (t_mul + (1 + (t_rl + (1 + t_up)))))) + 1)))))) ≤
                44 * n * n + 200 * n + 156 := by
              have h1 : 28 * n * n = 28 * (n * n) := by ring
              have h2 : 12 * n * n = 12 * (n * n) := by ring
              have h3 : 44 * n * n = 44 * (n * n) := by ring
              have h4 : 8 * (2 * n + 1) + 3 = 16 * n + 11 := by ring
              omega
            refine ⟨m11, _, ht_tot, by convert e1.seq hif1 using 1 <;> simp [coreStepBodyStmt, Stmt.seqs, Stmt.len, arrayLoad_len, ifNz_len] <;> omega,
              ⟨hSt11,
               fun u => by rw [hfr_tot.2.2 _ (by omega) (by have := baseG_add_n_le n; unfold baseG at this ⊢; have := hTL.heapStart_ge; unfold heapBase at this; have := u.isLt; have : 2 * n * n = n * n + n * n := (by ring); omega) (by unfold baseG baseKey; have := u.isLt; have : 2 * n * n = n * n + n * n := (by ring); omega)]; exact hPat u,
               fun u v => by
                 have huv : u.val * n + v.val < n * n := by
                   have h1 : (u.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n u.isLt
                   have h2 : (u.val + 1) * n = u.val * n + n := by ring
                   have := v.isLt; omega
                 rw [hfr_tot.2.2 _ (by omega) (by have := hTL.heapStart_ge; unfold baseQ heapBase at *; have : 2 * n * n = n * n + n * n := (by ring); omega) (by unfold baseQ baseKey; have : 2 * n * n = n * n + n * n := (by ring); omega)]
                 exact hQ u v,
               ⟨ks', ao', nd', dep', htbl_eq ▸ hTL'⟩,
               by rw [hfr_tot.1 _ (by omega) (by omega) (by omega), hmW],
               by rw [hfr_tot.1 _ (by omega) (by omega) (by omega), hmSK],
               fun l hl => by rw [hfr_tot.2.2 _ (by omega) (by omega) (by rcases hsa_disj with h | h <;> omega), hsk l hl],
               transFrame_trans hfr hfr_tot⟩,
              by rw [hupFr.2.1 rI (Or.inl rfl), hm10_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hmI],
              by rw [hupFr.2.1 rIRem (Or.inr (Or.inl rfl)), hm10_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hmIR],
              hSt11.rZ_eq, hSt11.r1_eq⟩
          · -- Invalid core transition (`rT6 = 0`): skip ifNz
            have hif3 := Exec.ifZero_true (B := valBound n) (m := m4) hc_if3
              (by omega)
              (by simp [coreIdealCheckStmt, coreIdealCheckStmt_len, coreUpperCheckStmt_len, coreRelLoopStmt_len, stmtCopyBlock, stmtMul, progTrieUpsert_len_55_cs, Stmt.mov, Stmt.seqs, Stmt.len]; omega)
              (by rw [hm4_6, if_neg hvalid]) Exec.nop
            have hif2 := Exec.ifZero_true (B := valBound n) (m := m2) hc_if2
              (by omega)
              (by simp [coreIdealCheckStmt, coreIdealCheckStmt_len, coreUpperCheckStmt_len, coreRelLoopStmt_len, stmtCopyBlock, stmtMul, progTrieUpsert_len_55_cs, Stmt.mov, Stmt.seqs, Stmt.len]; omega)
              (by simp [m2, hxI])
              (by simpa only [coreIdealCheckStmt, coreIdealCheckStmt_len, Stmt.seqs, Stmt.len, arrayLoad_len, ifNz_len, Nat.add_assoc] using e_ic.seq (e_uc.seq hif3))
            have hif1 := Exec.ifZero_true (B := valBound n) (m := m1) hc_if1
              (by omega)
              (by simp [coreIdealCheckStmt, coreIdealCheckStmt_len, coreUpperCheckStmt_len, coreRelLoopStmt_len, stmtCopyBlock, stmtMul, progTrieUpsert_len_55_cs, Stmt.mov, Stmt.seqs, Stmt.len]; omega)
              (by simp [m1, hxB]) (by simpa only [Stmt.seqs, Stmt.len, arrayLoad_len] using e2.seq hif2)
            have htbl_eq : (fun t => tbl₀ t + w * coreSumPrefix P B g hg s (x + 1) t) =
                (fun t => tbl₀ t + w * coreSumPrefix P B g hg s x t) := by
              funext t; rw [coreSumPrefix_succ P B g hg s hx t,
                if_neg (fun h => by rw [coreStep_iff_computable hs_ideal] at h; exact hvalid ⟨h.2.2.2.1, h.2.2.2.2.1⟩)]; simp
            refine ⟨m4, 2 + (1 + (2 + (1 + (t_ic + (t_uc + (1 + 0)))))), by omega,
              by simpa only [coreStepBodyStmt, Stmt.seqs, Stmt.len, arrayLoad_len] using e1.seq hif1,
              ⟨hSt4,
               fun u => by rw [hm4_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hPat u,
               fun u v => by rw [hm4_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hQ u v,
               ⟨ks, ao, nd, dep, htbl_eq ▸ trieListInv_of_mem_eq hTL
                 (hm4_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                 (hm4_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                 (hm4_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                 (fun a ha => hm4_eq a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))⟩,
               by rw [hm4_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hmW],
               by rw [hm4_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hmSK],
               fun l hl => by rw [hm4_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hsk l hl],
               transFrame_trans hfr hfr4⟩,
              by rw [hm4_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hmI],
              by rw [hm4_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hmIR],
              hSt4.rZ_eq, hSt4.r1_eq⟩)
  intro hc m ⟨hSt, hPat, hQ, hTL, hmW, hmSK, hsk, hm0⟩
  have hc' : Contains P_prog base (.forRange rZ r1 rI rIRem rN coreStepBodyStmt) := fun k hk => by
    have := hc k (by rw [progCoreSteps_len_eq]; exact hk)
    rwa [progCoreSteps_compile_eq] at this
  rcases hfor hc' m
    ⟨⟨hSt, hPat, hQ, by simpa [coreSumPrefix_zero] using hTL, hmW, hmSK, hsk,
      ⟨fun r _ _ _ => hm0 r, fun r _ => hm0 r, fun a _ _ _ => hm0 a⟩⟩,
     hSt.rN_eq, hSt.rZ_eq, hSt.r1_eq⟩ with
    ⟨m', t, ht, hexec, ⟨hSt', hPat', hQ', hTL', hmW', hmSK', hsk', hfr'⟩, _, _, _, _⟩
  have ht' : t ≤ n * (44 * n * n + 200 * n + 160) + 10 := by
    have : n * (44 * n * n + 200 * n + 156 + 4) = n * (44 * n * n + 200 * n + 160) := by ring
    omega
  exact ⟨m', t, ht', by rw [progCoreSteps_len_eq]; exact hexec, hSt', hPat', hQ', hTL', hmW', hmSK', hsk', hfr'⟩

end DeadlineDPRAM


