-- Prove2me | Definitions.hex_46.hex_b9.Def_ZI581_AMPL
-- name    : ZI581_AMPL
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T07:24:43.424972+00:00
-- url     : https://prove2.me/theorems/46b916e5-8c9f-4a99-a4c5-026e1181b481
-- title:
--   Zamir reduction library: AMPL
-- statement:
--   Library chunk: the verified machine implementation of the amplified inverter $I^+$ of Lemma 2.5 (rank-$r$ randomization, one oracle call, Woodbury correction, inverse test) with exact output distribution and cost, and the assembly of the machine program for Lemma 2.5 (amplification of an inverter with success probability $\varepsilon$ to success probability $1-\delta$).
-- source:
--   Or Zamir, Worst-Case to Average-Case Reductions for Basic Linear Algebra (STOC 2027 submission #581), Section 2 (Proposition 2.1, Lemmas 2.2-2.5, Theorem 1.1)

import Definitions.hex_5d.hex_bf.Def_ZI581_BLK34
import Definitions.hex_5d.hex_8f.Def_ZI581_PRO
import Definitions.hex_c9.hex_4d.Def_ZI581_AMPA

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ZamirInversion581.Mult.ZI
open ZamirInversion581.Mult ZamirInversion581.Mult.HL
variable {F : Type*}
theorem famp_wr_out' {a b : ℕ} {base x : ℤ} (h : ¬ (base ≤ x ∧ x < base + (a : ℤ) * b)) (mem : ℤ → F)
    (M : Matrix (Fin a) (Fin b) F) : wr a b mem base M x = mem x :=
  wr_out a b mem base M x (by omega)
theorem famp_addr_surj {a b : ℕ} {base x : ℤ} (h : base ≤ x ∧ x < base + (a : ℤ) * b) :
    ∃ p : Fin a × Fin b, base + (b : ℤ) * (p.1 : ℤ) + (p.2 : ℤ) = x := by
  obtain ⟨y, hy⟩ : ∃ y : ℕ, x = base + y := ⟨(x - base).toNat, by omega⟩
  subst hy
  have hy : y < a * b := by have := h.2; exact_mod_cast (by linarith : (y : ℤ) < (a : ℤ) * b)
  have hb : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · subst h0; simp at hy
    · exact h0
  refine ⟨(⟨y / b, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hy)⟩, ⟨y % b, Nat.mod_lt _ hb⟩), ?_⟩
  simp only
  have := Nat.div_add_mod y b
  have h2 : ((b * (y / b) + y % b : ℕ) : ℤ) = (y : ℤ) := by rw [this]
  rw [Nat.cast_add, Nat.cast_mul] at h2
  linarith
theorem famp_wr_zero_apply [Zero F] (a b : ℕ) (mem : ℤ → F) (base x : ℤ) :
    wr a b mem base 0 x = if base ≤ x ∧ x < base + (a : ℤ) * b then 0 else mem x := by
  split_ifs with h
  · obtain ⟨p, rfl⟩ := famp_addr_surj h
    rw [wr_addr]; rfl
  · exact famp_wr_out' h _ _
theorem famp_wr_comm {a b a' b' : ℕ} {base base' : ℤ} (h : Disj base (a * b) base' (a' * b'))
    (mem : ℤ → F) (M : Matrix (Fin a) (Fin b) F) (M' : Matrix (Fin a') (Fin b') F) :
    wr a b (wr a' b' mem base' M') base M = wr a' b' (wr a b mem base M) base' M' := by
  funext x
  simp only [Disj] at h
  push_cast at h
  by_cases hx : base ≤ x ∧ x < base + (a : ℤ) * b
  · obtain ⟨p, rfl⟩ := famp_addr_surj hx
    rw [wr_addr, famp_wr_out' (by omega), wr_addr]
  · rw [famp_wr_out' hx]
    by_cases hx' : base' ≤ x ∧ x < base' + (a' : ℤ) * b'
    · obtain ⟨q, rfl⟩ := famp_addr_surj hx'
      rw [wr_addr, wr_addr]
    · rw [famp_wr_out' hx', famp_wr_out' hx', famp_wr_out' hx]
theorem famp_wr_wr_same {a b : ℕ} (base : ℤ) (mem : ℤ → F) (M M' : Matrix (Fin a) (Fin b) F) :
    wr a b (wr a b mem base M) base M' = wr a b mem base M' := by
  funext x
  by_cases hx : base ≤ x ∧ x < base + (a : ℤ) * b
  · obtain ⟨p, rfl⟩ := famp_addr_surj hx
    rw [wr_addr, wr_addr]
  · rw [famp_wr_out' hx, famp_wr_out' hx, famp_wr_out' hx]
def famp_ZOn [Zero F] (mem : ℤ → F) (lo : ℤ) (len : ℕ) : Prop := ∀ x, lo ≤ x → x < lo + (len : ℤ) → mem x = 0
theorem famp_wr_zero_self [Zero F] {a b : ℕ} {base : ℤ} {mem : ℤ → F} (h : famp_ZOn mem base (a * b)) :
    wr a b mem base 0 = mem := by
  funext x
  rw [famp_wr_zero_apply]
  split_ifs with hx
  · exact (h x hx.1 (by push_cast; exact hx.2)).symm
  · rfl
theorem famp_ZOn_wr [Zero F] {a b : ℕ} {base lo : ℤ} {len : ℕ} {mem : ℤ → F} {M : Matrix (Fin a) (Fin b) F}
    (hd : Disj lo len base (a * b)) (h : famp_ZOn mem lo len) : famp_ZOn (wr a b mem base M) lo len := by
  intro x h1 h2
  simp only [Disj] at hd
  push_cast at hd
  rw [famp_wr_out' (by omega)]
  exact h x h1 h2
theorem famp_ZOn_mono [Zero F] {lo : ℤ} {len len' : ℕ} {mem : ℤ → F} (hl : len' ≤ len) (h : famp_ZOn mem lo len) :
    famp_ZOn mem lo len' := fun x h1 h2 => h x h1 (by omega)
theorem famp_zon_app [Zero F] {lo x : ℤ} {len a b : ℕ} {mem : ℤ → F} (h : famp_ZOn mem lo len)
    (hx : lo ≤ x ∧ x < lo + (a : ℤ) * b) (hab : a * b ≤ len) : mem x = 0 :=
  h x hx.1 (by
    have : ((a * b : ℕ) : ℤ) ≤ len := by exact_mod_cast hab
    push_cast at this; omega)
def famp_bk (ly : Lay) (k : ℕ) : ℤ := (k : ℤ) * (ly.Z : ℤ)
theorem famp_ireg_rB {ly : Lay} {st : AS F} (hL : LayOK ly st) (k : ℕ) (hk : k < 40) :
    st.ireg (rB k) = famp_bk ly k := by
  rw [hL.get _ (mem_constRegs_rB k hk), env_rB ly k hk, famp_bk]; push_cast; rfl
theorem famp_dRR {ly : Lay} {k k' : ℕ} (hk : k ≠ k') {l l' : ℕ} (hl : l ≤ ly.Z) (hl' : l' ≤ ly.Z) :
    Disj (famp_bk ly k) l (famp_bk ly k') l' := by
  simp only [Disj, famp_bk]
  have hl1 : (l : ℤ) ≤ ly.Z := by exact_mod_cast hl
  have hl2 : (l' : ℤ) ≤ ly.Z := by exact_mod_cast hl'
  have hZ : (0 : ℤ) ≤ ly.Z := by positivity
  rcases Nat.lt_or_gt_of_ne hk with h | h
  · left
    have : ((k : ℤ) + 1) ≤ k' := by exact_mod_cast h
    nlinarith
  · right
    have : ((k' : ℤ) + 1) ≤ k := by exact_mod_cast h
    nlinarith
theorem famp_dXR1 {ly : Lay} {b : ℤ} {len : ℕ} {ks : List ℕ} (hO : Outside ly b len ks) {k : ℕ} (hk : k ∈ ks)
    {l : ℕ} (hl : l ≤ ly.Z) : Disj b len (famp_bk ly k) l := by
  have := hO k hk
  simp only [Disj, famp_bk] at this ⊢
  have hl1 : (l : ℤ) ≤ ly.Z := by exact_mod_cast hl
  omega
theorem famp_dXR2 {ly : Lay} {b : ℤ} {len : ℕ} {ks : List ℕ} (hO : Outside ly b len ks) {k : ℕ} (hk : k ∈ ks)
    {l : ℕ} (hl : l ≤ ly.Z) : Disj (famp_bk ly k) l b len := by
  have := hO k hk
  simp only [Disj, famp_bk] at this ⊢
  have hl1 : (l : ℤ) ≤ ly.Z := by exact_mod_cast hl
  omega
theorem famp_RZ_ZOn [Zero F] {ly : Lay} {k : ℕ} {st : AS F} (h : RZ ly k st) : famp_ZOn st.mem (famp_bk ly k) ly.Z := by
  intro x h1 h2
  apply h x (by simpa [famp_bk] using h1)
  simp only [famp_bk] at h2; linarith
theorem famp_ZOn_RZ [Zero F] {ly : Lay} {k : ℕ} {st : AS F} (h : famp_ZOn st.mem (famp_bk ly k) ly.Z) : RZ ly k st := by
  intro x h1 h2
  apply h x (by simpa [famp_bk] using h1)
  simp only [famp_bk]; linarith
theorem famp_sizes {ly : Lay} {m : ℕ} (hm : m ≤ 2 * ly.n) :
    m * m ≤ ly.Z ∧ m * ly.r ≤ ly.Z ∧ ly.r * m ≤ ly.Z ∧ ly.r * ly.r ≤ ly.Z := by
  have h1 : m ≤ 2 * ly.n + ly.r := by omega
  have h2 : ly.r ≤ 2 * ly.n + ly.r := by omega
  simp only [Lay.Z, sq]
  exact ⟨Nat.mul_le_mul h1 h1, Nat.mul_le_mul h1 h2, Nat.mul_le_mul h2 h1, Nat.mul_le_mul h2 h2⟩
end ZamirInversion581.Mult.ZI
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ZamirInversion581.Mult.ZI
open ZamirInversion581.Mult ZamirInversion581.Mult.HL Matrix
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
noncomputable def fampA (rm ss : ℕ) : Stmt F :=
  .seq (sampleB rm rR (rB gU)) (.seq (sampleB rR rm (rB gVt))
    (.seq (mulB rm rR rm (rB gU) (rB gVt) (rB gZc)) (addB rm rm ss (rB gZc) (rB gY))))
def fampQ (rm : ℕ) : Stmt F := .ins (Instr.query rm (rB gY) (rB gJ))
noncomputable def fampD (rm : ℕ) : Stmt F :=
  .seq (mulB rm rm rR (rB gJ) (rB gU) (rB gJU))
  (.seq (mulB rR rm rm (rB gVt) (rB gJ) (rB gVJ))
  (.seq (mulB rR rm rR (rB gVt) (rB gJU) (rB gWi))
  (.seq (idSubB rR (rB gWi) (rB gW))
  (.seq (gjB rR (rB gW) (rB gWi) (rB gG1) (rB gG2))
  (.seq (mulB rm rR rR (rB gJU) (rB gWi) (rB gT1))
  (.seq (mulB rm rR rm (rB gT1) (rB gVJ) (rB gY))
  (addB rm rm (rB gJ) (rB gY) (rB gZc))))))))
noncomputable def fampC (rm ss : ℕ) : Stmt F := checkIdB rm rD ss (rB gZc) 125
noncomputable def fampZ (rm : ℕ) : Stmt F :=
  .seq (zeroB rm rR (rB gU)) (.seq (zeroB rR rm (rB gVt)) (.seq (zeroB rm rm (rB gY))
  (.seq (zeroB rm rm (rB gJ)) (.seq (zeroB rm rR (rB gJU)) (.seq (zeroB rR rm (rB gVJ))
  (.seq (zeroB rR rR (rB gW)) (.seq (zeroB rR rR (rB gWi)) (.seq (zeroB rm rR (rB gT1))
  (zeroB rm rm (rB gZc))))))))))
noncomputable def fampFin (rm : ℕ) : Stmt F :=
  .seq (.ifLe rOne 125 (.seq (copyB rm rm (rB gZc) (rB gAO)) (.ins (Instr.iinc 127))) .skip)
    (.seq (.ins (Instr.iset0 125)) (fampZ rm))
noncomputable def fampTr (rm ss : ℕ) : Stmt F :=
  .seq (fampA rm ss) (.seq (fampQ rm) (.seq (fampD rm) (.seq (fampC rm ss) (fampFin rm))))
noncomputable def fampLoop (rm ss : ℕ) : Stmt F :=
  .forUp 126 rS (.ifLe 127 rZero (fampTr rm ss) .skip)
noncomputable def fampE (rm sd : ℕ) : Stmt F :=
  .seq (.ins (Instr.iset0 126))
    (.ifLe rOne 127 (.seq (copyB rm rm (rB gAO) sd) (.seq (zeroB rm rm (rB gAO)) (.ins (Instr.iset0 127))))
      (zeroB rm rm sd))
noncomputable def fampProg (rm ss sd : ℕ) : Stmt F := .seq (fampLoop rm ss) (fampE rm sd)
theorem famp_lt100 {x : ℕ} (h : x ∈ constRegs) : x < 100 := by
  simp only [constRegs, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico] at h; omega
theorem famp_cr_lt : ∀ x ∈ constRegs, x < 100 := fun _ h => famp_lt100 h
theorem famp_rB_c (k : ℕ) (hk : k < 40 := by decide) : rB k ∈ constRegs := mem_constRegs_rB k hk
theorem famp_c_rR : rR ∈ constRegs := by decide
theorem famp_c_rS : rS ∈ constRegs := by decide
theorem famp_c_rD : rD ∈ constRegs := by decide
theorem famp_c_rOne : rOne ∈ constRegs := by decide
theorem famp_c_rZero : rZero ∈ constRegs := by decide
theorem famp_U {s t u : Finset ℕ} (h1 : s ⊆ u) (h2 : t ⊆ u) : s ∪ t ⊆ u := Finset.union_subset h1 h2
theorem fampA_wI (rm ss : ℕ) : (fampA (F := F) rm ss).wI ⊆ Finset.Ico 100 120 := by
  simp only [fampA, Stmt.wI]
  exact famp_U (sampleB_wI _ _ _) (famp_U (sampleB_wI _ _ _) (famp_U (mulB_wI _ _ _ _ _ _) (addB_wI _ _ _ _ _)))
theorem fampD_wI (rm : ℕ) : (fampD (F := F) rm).wI ⊆ Finset.Ico 100 120 := by
  simp only [fampD, Stmt.wI]
  exact famp_U (mulB_wI _ _ _ _ _ _) (famp_U (mulB_wI _ _ _ _ _ _) (famp_U (mulB_wI _ _ _ _ _ _)
    (famp_U (idSubB_wI _ _ _) (famp_U (gjB_wI _ _ _ _ _) (famp_U (mulB_wI _ _ _ _ _ _)
    (famp_U (mulB_wI _ _ _ _ _ _) (addB_wI _ _ _ _ _)))))))
theorem fampZ_wI (rm : ℕ) : (fampZ (F := F) rm).wI ⊆ Finset.Ico 100 120 := by
  simp only [fampZ, Stmt.wI]
  exact famp_U (zeroB_wI _ _ _) (famp_U (zeroB_wI _ _ _) (famp_U (zeroB_wI _ _ _) (famp_U (zeroB_wI _ _ _)
    (famp_U (zeroB_wI _ _ _) (famp_U (zeroB_wI _ _ _) (famp_U (zeroB_wI _ _ _) (famp_U (zeroB_wI _ _ _)
    (famp_U (zeroB_wI _ _ _) (zeroB_wI _ _ _)))))))))
theorem famp_sub120 : Finset.Ico 100 120 ⊆ insert 125 (insert 127 (Finset.Ico 100 125)) := by
  intro x hx; simp only [Finset.mem_Ico] at hx; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
theorem famp_sub125 : insert 125 (Finset.Ico 100 125) ⊆ insert 125 (insert 127 (Finset.Ico 100 125)) := by
  intro x hx; simp only [Finset.mem_insert, Finset.mem_Ico] at hx ⊢; omega
theorem fampTr_wI (rm ss : ℕ) : (fampTr (F := F) rm ss).wI ⊆ insert 125 (insert 127 (Finset.Ico 100 125)) := by
  simp only [fampTr, fampFin, fampQ, fampC, Stmt.wI]
  refine famp_U ((fampA_wI _ _).trans famp_sub120) (famp_U (by simp [insWI]) (famp_U ((fampD_wI _).trans famp_sub120)
    (famp_U ((checkIdB_wI _ _ _ _ _).trans famp_sub125) (famp_U (famp_U (famp_U ((copyB_wI _ _ _ _).trans famp_sub120)
      (by simp [insWI])) (by simp)) (famp_U (by simp [insWI]) ((fampZ_wI _).trans famp_sub120))))))
theorem fampProg_wI (rm ss sd : ℕ) : (fampProg (F := F) rm ss sd).wI ⊆ Finset.Ico 100 130 := by
  have h1 : insert 125 (insert 127 (Finset.Ico 100 125)) ⊆ Finset.Ico 100 130 := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_Ico] at hx ⊢; omega
  have h2 : Finset.Ico 100 120 ⊆ Finset.Ico 100 130 := Finset.Ico_subset_Ico le_rfl (by norm_num)
  simp only [fampProg, fampLoop, fampE, Stmt.wI]
  refine famp_U (Finset.insert_subset (by simp) (famp_U ((fampTr_wI _ _).trans h1) (by simp)))
    (famp_U (by simp [insWI]) (famp_U (famp_U ((copyB_wI _ _ _ _).trans h2) (famp_U ((zeroB_wI _ _ _).trans h2)
      (by simp [insWI]))) ((zeroB_wI _ _ _).trans h2)))
theorem famp_lts : rR < 100 ∧ rS < 100 ∧ rD < 100 ∧ rB gU < 100 ∧ rB gVt < 100 ∧ rB gY < 100 ∧ rB gJ < 100 ∧
    rB gJU < 100 ∧ rB gVJ < 100 ∧ rB gW < 100 ∧ rB gWi < 100 ∧ rB gT1 < 100 ∧ rB gZc < 100 ∧ rB gG1 < 100 ∧
    rB gG2 < 100 ∧ rB gAO < 100 := by decide
theorem fampTr_wf (rm ss : ℕ) (hrm : rm ∈ constRegs) (hss : ss ∈ constRegs) : (fampTr (F := F) rm ss).WF := by
  have p := famp_lt100 hrm
  have q := famp_lt100 hss
  have L := famp_lts
  simp only [fampTr, fampA, fampQ, fampD, fampC, fampFin, fampZ, Stmt.WF]
  refine ⟨⟨sampleB_wf _ _ _ (by omega), sampleB_wf _ _ _ (by omega), mulB_wf _ _ _ _ _ _ (by omega),
    addB_wf _ _ _ _ _ (by omega)⟩, rfl, ⟨mulB_wf _ _ _ _ _ _ (by omega), mulB_wf _ _ _ _ _ _ (by omega),
    mulB_wf _ _ _ _ _ _ (by omega), idSubB_wf _ _ _ (by omega), gjB_wf _ _ _ _ _ (by omega),
    mulB_wf _ _ _ _ _ _ (by omega), mulB_wf _ _ _ _ _ _ (by omega), addB_wf _ _ _ _ _ (by omega)⟩,
    checkIdB_wf _ _ _ _ _ (by omega) (by omega), ⟨⟨copyB_wf _ _ _ _ (by omega), rfl⟩, trivial⟩, rfl,
    zeroB_wf _ _ _ (by omega), zeroB_wf _ _ _ (by omega), zeroB_wf _ _ _ (by omega), zeroB_wf _ _ _ (by omega),
    zeroB_wf _ _ _ (by omega), zeroB_wf _ _ _ (by omega), zeroB_wf _ _ _ (by omega), zeroB_wf _ _ _ (by omega),
    zeroB_wf _ _ _ (by omega), zeroB_wf _ _ _ (by omega)⟩
theorem fampProg_wf (rm ss sd : ℕ) (hrm : rm ∈ constRegs) (hss : ss ∈ constRegs) (hsd : sd ∈ constRegs) :
    (fampProg (F := F) rm ss sd).WF := by
  have p := famp_lt100 hrm
  have r := famp_lt100 hsd
  have L := famp_lts
  have h1 : (126 : ℕ) ∉ (Stmt.ifLe 127 rZero (fampTr (F := F) rm ss) Stmt.skip).wI := by
    intro h; simp only [Stmt.wI, Finset.union_empty] at h
    have := fampTr_wI (F := F) rm ss h; simp only [Finset.mem_insert, Finset.mem_Ico] at this; omega
  have h2 : rS ∉ (Stmt.ifLe 127 rZero (fampTr (F := F) rm ss) Stmt.skip).wI := by
    intro h; simp only [Stmt.wI, Finset.union_empty] at h
    have := fampTr_wI (F := F) rm ss h; simp only [Finset.mem_insert, Finset.mem_Ico] at this; omega
  simp only [fampProg, fampLoop, fampE]
  refine ⟨⟨by decide, h1, h2, fampTr_wf rm ss hrm hss, trivial⟩, rfl, ⟨copyB_wf _ _ _ _ (by omega),
    zeroB_wf _ _ _ (by omega), rfl⟩, zeroB_wf _ _ _ (by omega)⟩
theorem famp_okq (rm a c : ℕ) (hrm : rm ∈ constRegs) : (Stmt.ins (F := F) (Instr.query rm a c)).OkC constRegs :=
  ⟨by simp [insWI], by intro r a' c' h; cases h; exact hrm⟩
theorem famp_oki (x : ℕ) (hx : 100 ≤ x) (i : Instr F) (hi : insWI i ⊆ {x}) (hq : ∀ r a c, i ≠ Instr.query r a c) :
    (Stmt.ins i).OkC constRegs :=
  ⟨fun r hr hc => by have := hi hr; simp at this; subst this; have := famp_lt100 hc; omega,
   fun r a c h => absurd h (hq r a c)⟩
theorem fampTr_okC (rm ss : ℕ) (hrm : rm ∈ constRegs) (hss : ss ∈ constRegs) :
    (fampTr (F := F) rm ss).OkC constRegs := by
  have c := famp_cr_lt
  simp only [fampTr, fampA, fampQ, fampD, fampC, fampFin, fampZ, Stmt.OkC]
  refine ⟨⟨sampleB_okC _ _ _ _ c hrm famp_c_rR, sampleB_okC _ _ _ _ c famp_c_rR hrm,
    mulB_okC _ _ _ _ _ _ _ c hrm famp_c_rR hrm, addB_okC _ _ _ _ _ _ c hrm hrm⟩, famp_okq _ _ _ hrm,
    ⟨mulB_okC _ _ _ _ _ _ _ c hrm hrm famp_c_rR, mulB_okC _ _ _ _ _ _ _ c famp_c_rR hrm hrm,
    mulB_okC _ _ _ _ _ _ _ c famp_c_rR hrm famp_c_rR, idSubB_okC _ _ _ _ c famp_c_rR, gjB_okC _ _ _ _ _ _ c famp_c_rR,
    mulB_okC _ _ _ _ _ _ _ c hrm famp_c_rR famp_c_rR, mulB_okC _ _ _ _ _ _ _ c hrm famp_c_rR hrm,
    addB_okC _ _ _ _ _ _ c hrm hrm⟩,
    checkIdB_okC _ _ _ _ _ hrm famp_c_rD (by omega), ⟨⟨copyB_okC _ _ _ _ _ c hrm hrm,
      famp_oki 127 (by omega) _ (by simp [insWI]) (by intro r a c h; cases h)⟩, trivial⟩,
    famp_oki 125 (by omega) _ (by simp [insWI]) (by intro r a c h; cases h),
    zeroB_okC _ _ _ _ c hrm famp_c_rR, zeroB_okC _ _ _ _ c famp_c_rR hrm, zeroB_okC _ _ _ _ c hrm hrm,
    zeroB_okC _ _ _ _ c hrm hrm, zeroB_okC _ _ _ _ c hrm famp_c_rR, zeroB_okC _ _ _ _ c famp_c_rR hrm,
    zeroB_okC _ _ _ _ c famp_c_rR famp_c_rR, zeroB_okC _ _ _ _ c famp_c_rR famp_c_rR,
    zeroB_okC _ _ _ _ c hrm famp_c_rR, zeroB_okC _ _ _ _ c hrm hrm⟩
theorem fampProg_okC (rm ss sd : ℕ) (hrm : rm ∈ constRegs) (hss : ss ∈ constRegs) (hsd : sd ∈ constRegs) :
    (fampProg (F := F) rm ss sd).OkC constRegs := by
  have c := famp_cr_lt
  have h126 : (126 : ℕ) ∉ constRegs := by decide
  simp only [fampProg, fampLoop, fampE, Stmt.OkC]
  refine ⟨⟨famp_c_rS, h126, fampTr_okC rm ss hrm hss, trivial⟩,
    famp_oki 126 (by omega) _ (by simp [insWI]) (by intro r a c h; cases h),
    ⟨copyB_okC _ _ _ _ _ c hrm hrm, zeroB_okC _ _ _ _ c hrm hrm,
      famp_oki 127 (by omega) _ (by simp [insWI]) (by intro r a c h; cases h)⟩, zeroB_okC _ _ _ _ c hrm hrm⟩
end ZamirInversion581.Mult.ZI
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ZamirInversion581.Mult.ZI
open ZamirInversion581.Mult ZamirInversion581.Mult.HL Matrix
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
noncomputable def famp_P (m r d : ℕ) : ℝ :=
  ((m : ℝ) + 1) ^ 2 * ((r : ℝ) + 1) + ((m : ℝ) + 1) * ((r : ℝ) + 1) ^ 2
    + ((r : ℝ) + 1) ^ 3 + ((d : ℝ) + 1) * ((m : ℝ) + 1) ^ 2
theorem famp_P_ge (m r d : ℕ) : 1 ≤ famp_P m r d ∧
    ((m : ℝ) + 1) * ((r : ℝ) + 1) ≤ famp_P m r d ∧ ((m : ℝ) + 1) ^ 2 ≤ famp_P m r d ∧
    ((r : ℝ) + 1) ^ 2 ≤ famp_P m r d := by
  unfold famp_P
  have hM : (1 : ℝ) ≤ (m : ℝ) + 1 := by have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m); linarith
  have hR : (1 : ℝ) ≤ (r : ℝ) + 1 := by have := (Nat.cast_nonneg r : (0 : ℝ) ≤ r); linarith
  have hD : (1 : ℝ) ≤ (d : ℝ) + 1 := by have := (Nat.cast_nonneg d : (0 : ℝ) ≤ d); linarith
  set M := (m : ℝ) + 1
  set R := (r : ℝ) + 1
  set D := (d : ℝ) + 1
  have h1 : 0 ≤ M ^ 2 * R := by positivity
  have h2 : 0 ≤ M * R ^ 2 := by positivity
  have h3 : 1 ≤ R ^ 3 := one_le_pow₀ hR
  have h4 : M ^ 2 ≤ D * M ^ 2 := by nlinarith
  have h5 : M * R ≤ M ^ 2 * R := by nlinarith
  have h6 : R ^ 2 ≤ R ^ 3 := by nlinarith
  have h7 : 0 ≤ D * M ^ 2 := by positivity
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
theorem fampTr_tub (ly : Lay) (T : ℕ → ℝ) (rm ss : ℕ) (hrm : rm ∈ constRegs) :
    (fampTr (F := F) rm ss).tub T ly.env ≤ T (ly.env rm) + 3000 * famp_P (ly.env rm) ly.r ly.d := by
  simp only [fampTr, fampA, fampQ, fampD, fampC, fampFin, fampZ, Stmt.tub]
  have a1 := sampleB_tub (F := F) rm rR (rB gU) T ly.env
  have a2 := sampleB_tub (F := F) rR rm (rB gVt) T ly.env
  have a3 := mulB_tub (F := F) rm rR rm (rB gU) (rB gVt) (rB gZc) T ly.env
  have a4 := addB_tub (F := F) rm rm ss (rB gZc) (rB gY) T ly.env
  have d1 := mulB_tub (F := F) rm rm rR (rB gJ) (rB gU) (rB gJU) T ly.env
  have d2 := mulB_tub (F := F) rR rm rm (rB gVt) (rB gJ) (rB gVJ) T ly.env
  have d3 := mulB_tub (F := F) rR rm rR (rB gVt) (rB gJU) (rB gWi) T ly.env
  have d4 := idSubB_tub (F := F) rR (rB gWi) (rB gW) T ly.env
  have d5 := gjB_tub (F := F) rR (rB gW) (rB gWi) (rB gG1) (rB gG2) T ly.env
  have d6 := mulB_tub (F := F) rm rR rR (rB gJU) (rB gWi) (rB gT1) T ly.env
  have d7 := mulB_tub (F := F) rm rR rm (rB gT1) (rB gVJ) (rB gY) T ly.env
  have d8 := addB_tub (F := F) rm rm (rB gJ) (rB gY) (rB gZc) T ly.env
  have c1 := checkIdB_tub (F := F) ly rm rD ss (rB gZc) 125 T hrm famp_c_rD
  have f1 := copyB_tub (F := F) rm rm (rB gZc) (rB gAO) T ly.env
  have z1 := zeroB_tub (F := F) rm rR (rB gU) T ly.env
  have z2 := zeroB_tub (F := F) rR rm (rB gVt) T ly.env
  have z3 := zeroB_tub (F := F) rm rm (rB gY) T ly.env
  have z4 := zeroB_tub (F := F) rm rm (rB gJ) T ly.env
  have z5 := zeroB_tub (F := F) rm rR (rB gJU) T ly.env
  have z6 := zeroB_tub (F := F) rR rm (rB gVJ) T ly.env
  have z7 := zeroB_tub (F := F) rR rR (rB gW) T ly.env
  have z8 := zeroB_tub (F := F) rR rR (rB gWi) T ly.env
  have z9 := zeroB_tub (F := F) rm rR (rB gT1) T ly.env
  have z10 := zeroB_tub (F := F) rm rm (rB gZc) T ly.env
  rw [env_rR] at a1 a2 a3 d1 d2 d3 d4 d5 d6 d7 z1 z2 z5 z6 z7 z8 z9
  rw [env_rD] at c1
  have hmax : max ((copyB (F := F) rm rm (rB gZc) (rB gAO)).tub T ly.env + 1) (0 : ℝ) ≤
      20 * ((ly.env rm : ℝ) + 1) * ((ly.env rm : ℝ) + 1) + 1 := by
    apply max_le (by linarith); positivity
  obtain ⟨p1, p2, p3, p4⟩ := famp_P_ge (ly.env rm) ly.r ly.d
  have hM : (1 : ℝ) ≤ (ly.env rm : ℝ) + 1 := by have := (Nat.cast_nonneg (ly.env rm) : (0 : ℝ) ≤ _); linarith
  have hR : (1 : ℝ) ≤ (ly.r : ℝ) + 1 := by have := (Nat.cast_nonneg ly.r : (0 : ℝ) ≤ _); linarith
  have hD : (1 : ℝ) ≤ (ly.d : ℝ) + 1 := by have := (Nat.cast_nonneg ly.d : (0 : ℝ) ≤ _); linarith
  unfold famp_P at p1 p2 p3 p4 ⊢
  set M := (ly.env rm : ℝ) + 1
  set R := (ly.r : ℝ) + 1
  set D := (ly.d : ℝ) + 1
  have q1 : 0 ≤ M ^ 2 * R := by positivity
  have q2 : 0 ≤ M * R ^ 2 := by positivity
  have q3 : 0 ≤ R ^ 3 := by positivity
  have q4 : 0 ≤ D * M ^ 2 := by positivity
  have e1 : M * R * M = M ^ 2 * R := by ring
  have e2 : M * M * R = M ^ 2 * R := by ring
  have e3 : R * M * M = M ^ 2 * R := by ring
  have e4 : R * M * R = M * R ^ 2 := by ring
  have e5 : M * R * R = M * R ^ 2 := by ring
  have e6 : R * R * R = R ^ 3 := by ring
  have e7 : R * M = M * R := by ring
  have e8 : M * M = M ^ 2 := by ring
  have e9 : R * R = R ^ 2 := by ring
  have e10 : D * M ^ 2 = D * M ^ 2 := rfl
  simp only [mul_assoc] at *
  linarith
theorem fampProg_tub (ly : Lay) (T : ℕ → ℝ) (hT : ∀ x, 0 ≤ T x) (rm ss sd : ℕ) (hrm : rm ∈ constRegs) :
    (fampProg (F := F) rm ss sd).tub T ly.env ≤
      (ly.s : ℝ) * T (ly.env rm) + ((ly.s : ℝ) + 1) * (10000 * famp_P (ly.env rm) ly.r ly.d) := by
  simp only [fampProg, fampLoop, fampE, Stmt.tub]
  have t1 := fampTr_tub (F := F) ly T rm ss hrm
  have f1 := copyB_tub (F := F) rm rm (rB gAO) sd T ly.env
  have f2 := zeroB_tub (F := F) rm rm (rB gAO) T ly.env
  have f3 := zeroB_tub (F := F) rm rm sd T ly.env
  rw [env_rS]
  obtain ⟨p1, p2, p3, p4⟩ := famp_P_ge (ly.env rm) ly.r ly.d
  have hTm := hT (ly.env rm)
  set P := famp_P (ly.env rm) ly.r ly.d
  have hs : (0 : ℝ) ≤ ly.s := Nat.cast_nonneg _
  have hmax1 : max ((fampTr (F := F) rm ss).tub T ly.env) (0 : ℝ) ≤
      T (ly.env rm) + 3000 * P := by
    apply max_le t1; nlinarith
  have hmax2 : max ((copyB (F := F) rm rm (rB gAO) sd).tub T ly.env +
      ((zeroB (F := F) rm rm (rB gAO)).tub T ly.env + 1)) ((zeroB (F := F) rm rm sd).tub T ly.env) ≤ 100 * P := by
    apply max_le <;> nlinarith
  have hl : (ly.s : ℝ) * (2 + max ((fampTr (F := F) rm ss).tub T ly.env) (0 : ℝ) + 3) ≤
      (ly.s : ℝ) * (T (ly.env rm) + 3000 * P + 5) := by
    apply mul_le_mul_of_nonneg_left _ hs; linarith
  have hsP : (ly.s : ℝ) ≤ ly.s * P := by nlinarith
  nlinarith
end ZamirInversion581.Mult.ZI
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ZamirInversion581.Mult.ZI
open ZamirInversion581.Mult ZamirInversion581.Mult.HL Matrix
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
theorem famp_ev_seq (I : InversionOracle F) (s t : Stmt F) (a : AS F) :
    evalA I (.seq s t) a = (evalA I s a).bind (evalA I t) := rfl
theorem famp_ev_ifLe (I : InversionOracle F) (x y : ℕ) (s t : Stmt F) (a : AS F) :
    evalA I (.ifLe x y s t) a = if a.ireg x ≤ a.ireg y then evalA I s a else evalA I t a := rfl
theorem famp_ev_skip (I : InversionOracle F) (a : AS F) : evalA I .skip a = PMF.pure a := rfl
theorem famp_ev_iinc (I : InversionOracle F) (d : ℕ) (a : AS F) :
    evalA I (.ins (Instr.iinc d)) a = PMF.pure { a with ireg := Function.update a.ireg d (a.ireg d + 1) } := rfl
theorem famp_ev_iset0 (I : InversionOracle F) (d : ℕ) (a : AS F) :
    evalA I (.ins (Instr.iset0 d)) a = PMF.pure { a with ireg := Function.update a.ireg d 0 } := rfl
theorem famp_ev_forUp (I : InversionOracle F) (i lim : ℕ) (body : Stmt F) (a : AS F) :
    evalA I (.forUp i lim body) a =
      loopA (evalA I body) i (a.ireg lim).toNat { a with ireg := Function.update a.ireg i 0 } := rfl
theorem famp_map_eq_bind {α β : Type*} (p : PMF α) (f : α → β) :
    p.map f = p.bind fun a => PMF.pure (f a) := rfl
theorem famp_ev_query (I : InversionOracle F) (rm a c : ℕ) (st : AS F) (m : ℕ) (hm : st.ireg rm = m) :
    evalA I (.ins (Instr.query rm a c)) st =
      (I m (rd m m st.mem (st.ireg a))).map fun W => { st with mem := wr m m st.mem (st.ireg c) W } := by
  have h : (st.ireg rm).toNat = m := by rw [hm]; simp
  subst h
  simp only [evalA, basicA, readMat_eq, writeMat_eq]
theorem famp_ZOn_wr_iff {a b : ℕ} {base lo : ℤ} {len : ℕ} {mem : ℤ → F} {M : Matrix (Fin a) (Fin b) F}
    (hd : Disj lo len base (a * b)) : famp_ZOn (wr a b mem base M) lo len ↔ famp_ZOn mem lo len := by
  refine ⟨fun h x h1 h2 => ?_, famp_ZOn_wr hd⟩
  simp only [Disj] at hd
  push_cast at hd
  rw [← famp_wr_out' (a := a) (b := b) (base := base) (by omega) mem M]
  exact h x h1 h2
theorem famp_zon_cast {mem : ℤ → F} {lo : ℤ} {a b : ℕ} (h : famp_ZOn mem lo (a * b)) :
    ∀ x, lo ≤ x → x < lo + (a : ℤ) * b → mem x = 0 := fun x h1 h2 => h x h1 (by push_cast; exact h2)
theorem famp_TZm {lo hi : ℕ} {st : AS F} (h : TZ lo hi st) {M : ℤ → F} : TZ lo hi { st with mem := M } := h
theorem famp_w_sample (I : InversionOracle F) {ra rb sd : ℕ} (hp : ra < 100 ∧ rb < 100 ∧ sd < 100)
    {st : AS F} {a b : ℕ} {bd : ℤ} (ha : st.ireg ra = a) (hb : st.ireg rb = b) (hd : st.ireg sd = bd)
    (hT : TZ 100 120 st) : ∀ M : ℤ → F,
    evalA I (sampleB ra rb sd) { st with mem := M } = (unifM a b).map fun X => { st with mem := wr a b M bd X } :=
  fun M => sampleB_spec I ra rb sd hp { st with mem := M } a b bd ha hb hd hT
theorem famp_w_mul (I : InversionOracle F) {ra rb rc s1 s2 sd : ℕ}
    (hp : ra < 100 ∧ rb < 100 ∧ rc < 100 ∧ s1 < 100 ∧ s2 < 100 ∧ sd < 100)
    {st : AS F} {a b c : ℕ} {b1 b2 bd : ℤ} (ha : st.ireg ra = a) (hb : st.ireg rb = b) (hc : st.ireg rc = c)
    (h1 : st.ireg s1 = b1) (h2 : st.ireg s2 = b2) (hd : st.ireg sd = bd) (hT : TZ 100 120 st)
    (hdisj1 : Disj b1 (a * b) bd (a * c)) (hdisj2 : Disj b2 (b * c) bd (a * c)) : ∀ M : ℤ → F,
    evalA I (mulB ra rb rc s1 s2 sd) { st with mem := M } =
      PMF.pure { st with mem := wr a c M bd (rd a b M b1 * rd b c M b2) } :=
  fun M => mulB_spec I ra rb rc s1 s2 sd hp { st with mem := M } a b c b1 b2 bd ha hb hc h1 h2 hd hT hdisj1 hdisj2
theorem famp_w_add (I : InversionOracle F) {ra rb s1 s2 sd : ℕ}
    (hp : ra < 100 ∧ rb < 100 ∧ s1 < 100 ∧ s2 < 100 ∧ sd < 100)
    {st : AS F} {a b : ℕ} {b1 b2 bd : ℤ} (ha : st.ireg ra = a) (hb : st.ireg rb = b)
    (h1 : st.ireg s1 = b1) (h2 : st.ireg s2 = b2) (hd : st.ireg sd = bd) (hT : TZ 100 120 st)
    (hdisj1 : Disj b1 (a * b) bd (a * b)) (hdisj2 : Disj b2 (a * b) bd (a * b)) : ∀ M : ℤ → F,
    evalA I (addB ra rb s1 s2 sd) { st with mem := M } =
      PMF.pure { st with mem := wr a b M bd (rd a b M b1 + rd a b M b2) } :=
  fun M => addB_spec I ra rb s1 s2 sd hp { st with mem := M } a b b1 b2 bd ha hb h1 h2 hd hT hdisj1 hdisj2
theorem famp_w_idSub (I : InversionOracle F) {ra ss sd : ℕ} (hp : ra < 100 ∧ ss < 100 ∧ sd < 100)
    {st : AS F} {a : ℕ} {bs bd : ℤ} (ha : st.ireg ra = a) (hs : st.ireg ss = bs) (hd : st.ireg sd = bd)
    (hT : TZ 100 120 st) (hdisj : Disj bs (a * a) bd (a * a)) : ∀ M : ℤ → F,
    evalA I (idSubB ra ss sd) { st with mem := M } = PMF.pure { st with mem := wr a a M bd (1 - rd a a M bs) } :=
  fun M => idSubB_spec I ra ss sd hp { st with mem := M } a bs bd ha hs hd hT hdisj
theorem famp_w_gj (I : InversionOracle F) {rr ss sd sg1 sg2 : ℕ}
    (hp : rr < 100 ∧ ss < 100 ∧ sd < 100 ∧ sg1 < 100 ∧ sg2 < 100)
    {st : AS F} {r : ℕ} {bs bd bg1 bg2 : ℤ} (hr : st.ireg rr = r) (hs : st.ireg ss = bs) (hd : st.ireg sd = bd)
    (hg1 : st.ireg sg1 = bg1) (hg2 : st.ireg sg2 = bg2) (hT : TZ 100 120 st)
    (hd1 : Disj bs (r * r) bd (r * r)) (hd2 : Disj bs (r * r) bg1 (r * r)) (hd3 : Disj bs (r * r) bg2 (r * r))
    (hd4 : Disj bd (r * r) bg1 (r * r)) (hd5 : Disj bd (r * r) bg2 (r * r)) (hd6 : Disj bg1 (r * r) bg2 (r * r)) :
    ∀ M : ℤ → F, famp_ZOn M bg1 (r * r) → famp_ZOn M bg2 (r * r) →
    evalA I (gjB rr ss sd sg1 sg2) { st with mem := M } = PMF.pure { st with mem := wr r r M bd (rd r r M bs)⁻¹ } :=
  fun M hz1 hz2 => gjB_spec I rr ss sd sg1 sg2 hp { st with mem := M } r bs bd bg1 bg2 hr hs hd hg1 hg2 hT
    (famp_zon_cast hz1) (famp_zon_cast hz2) hd1 hd2 hd3 hd4 hd5 hd6
theorem famp_w_zero (I : InversionOracle F) {ra rb sd : ℕ} (hp : ra < 100 ∧ rb < 100 ∧ sd < 100)
    {st : AS F} {a b : ℕ} {bd : ℤ} (ha : st.ireg ra = a) (hb : st.ireg rb = b) (hd : st.ireg sd = bd)
    (hT : TZ 100 120 st) : ∀ M : ℤ → F,
    evalA I (zeroB ra rb sd) { st with mem := M } = PMF.pure { st with mem := wr a b M bd 0 } :=
  fun M => zeroB_spec I ra rb sd hp { st with mem := M } a b bd ha hb hd hT
noncomputable def famp_memA (ly : Lay) (m : ℕ) (mem : ℤ → F) (X : Matrix (Fin m) (Fin m) F)
    (U : Matrix (Fin m) (Fin ly.r) F) (Vt : Matrix (Fin ly.r) (Fin m) F) : ℤ → F :=
  wr m m (wr m m (wr ly.r m (wr m ly.r mem (famp_bk ly gU) U) (famp_bk ly gVt) Vt) (famp_bk ly gZc) (U * Vt)) (famp_bk ly gY) (X + U * Vt)
noncomputable def famp_memD (ly : Lay) (m : ℕ) (mem : ℤ → F) (U : Matrix (Fin m) (Fin ly.r) F)
    (Vt : Matrix (Fin ly.r) (Fin m) F) (J : Matrix (Fin m) (Fin m) F) : ℤ → F :=
  wr m m (wr m m (wr m ly.r (wr ly.r ly.r (wr ly.r ly.r (wr ly.r ly.r (wr ly.r m (wr m ly.r mem
    (famp_bk ly gJU) (J * U)) (famp_bk ly gVJ) (Vt * J)) (famp_bk ly gWi) (Vt * (J * U))) (famp_bk ly gW) (1 - Vt * (J * U)))
    (famp_bk ly gWi) (1 - Vt * (J * U))⁻¹) (famp_bk ly gT1) (J * U * (1 - Vt * (J * U))⁻¹))
    (famp_bk ly gY) (J * U * (1 - Vt * (J * U))⁻¹ * (Vt * J))) (famp_bk ly gZc) (J + J * U * (1 - Vt * (J * U))⁻¹ * (Vt * J))
noncomputable def famp_zm (ly : Lay) (m : ℕ) (mem : ℤ → F) : ℤ → F :=
  wr m m (wr m ly.r (wr ly.r ly.r (wr ly.r ly.r (wr ly.r m (wr m ly.r (wr m m (wr m m (wr ly.r m
    (wr m ly.r mem (famp_bk ly gU) 0) (famp_bk ly gVt) 0) (famp_bk ly gY) 0) (famp_bk ly gJ) 0) (famp_bk ly gJU) 0) (famp_bk ly gVJ) 0)
    (famp_bk ly gW) 0) (famp_bk ly gWi) 0) (famp_bk ly gT1) 0) (famp_bk ly gZc) 0
theorem famp_A (I : InversionOracle F) (ly : Lay) (rm ss : ℕ) (hrm : rm ∈ constRegs) (hss : ss ∈ constRegs)
    (st : AS F) (m : ℕ) (bs : ℤ) (hL : LayOK ly st) (hT : TZ 100 120 st) (hm : st.ireg rm = m)
    (hm2 : m ≤ 2 * ly.n) (hs : st.ireg ss = bs) (hO : Outside ly bs (m * m) ampRegions) :
    evalA I (fampA rm ss) st = (unifM m ly.r).bind fun U => (unifM ly.r m).map fun Vt =>
      { st with mem := famp_memA ly m st.mem (rd m m st.mem bs) U Vt } := by
  obtain ⟨hmm, hmr, hrm', hrr⟩ := famp_sizes hm2
  have hr : st.ireg rR = ly.r := by rw [hL.get _ famp_c_rR, env_rR]
  have p := famp_lt100 hrm
  have q := famp_lt100 hss
  have L := famp_lts
  rw [fampA, famp_ev_seq, sampleB_spec I _ _ _ (by omega) st m ly.r _ hm hr (famp_ireg_rB hL gU (by decide)) hT,
    PMF.bind_map]
  congr 1; funext U
  rw [Function.comp_apply, famp_ev_seq, famp_w_sample I (by omega) hr hm
    (famp_ireg_rB hL gVt (by decide)) hT, PMF.bind_map, famp_map_eq_bind]
  congr 1; funext Vt
  try dsimp only [Function.comp_apply]
  rw [famp_ev_seq, famp_w_mul I (by omega) hm hr hm
    (famp_ireg_rB hL gU (by decide)) (famp_ireg_rB hL gVt (by decide)) (famp_ireg_rB hL gZc (by decide)) hT
    (famp_dRR (by decide) hmr hmm) (famp_dRR (by decide) hrm' hmm), PMF.pure_bind]
  try dsimp only
  rw [famp_w_add I (by omega) hm hm hs (famp_ireg_rB hL gZc (by decide))
    (famp_ireg_rB hL gY (by decide)) hT (famp_dXR1 hO (by decide) hmm) (famp_dRR (by decide) hmm hmm)]
  simp (disch := first
    | exact famp_dRR (by decide) (by assumption) (by assumption)
    | exact famp_dXR1 hO (by decide) (by assumption)
    | exact famp_dXR2 hO (by decide) (by assumption)) only [rd_wr_same, rd_wr_disj, famp_memA]
theorem famp_D (I : InversionOracle F) (ly : Lay) (rm : ℕ) (hrm : rm ∈ constRegs)
    (st : AS F) (m : ℕ) (hL : LayOK ly st) (hT : TZ 100 120 st) (hm : st.ireg rm = m)
    (hm2 : m ≤ 2 * ly.n) (U : Matrix (Fin m) (Fin ly.r) F) (Vt : Matrix (Fin ly.r) (Fin m) F)
    (J : Matrix (Fin m) (Fin m) F) (M : ℤ → F)
    (hU : rd m ly.r M (famp_bk ly gU) = U) (hV : rd ly.r m M (famp_bk ly gVt) = Vt) (hJ : rd m m M (famp_bk ly gJ) = J)
    (hG1 : famp_ZOn M (famp_bk ly gG1) (ly.r * ly.r)) (hG2 : famp_ZOn M (famp_bk ly gG2) (ly.r * ly.r)) :
    evalA I (fampD rm) { st with mem := M } = PMF.pure { st with mem := famp_memD ly m M U Vt J } := by
  obtain ⟨hmm, hmr, hrm', hrr⟩ := famp_sizes hm2
  have hr : st.ireg rR = ly.r := by rw [hL.get _ famp_c_rR, env_rR]
  have p := famp_lt100 hrm
  have L := famp_lts
  have b := fun k (hk : k < 40) => famp_ireg_rB hL k hk
  rw [fampD, famp_ev_seq, famp_w_mul I (by omega) hm hm hr (b gJ (by decide)) (b gU (by decide)) (b gJU (by decide)) hT
    (famp_dRR (by decide) hmm hmr) (famp_dRR (by decide) hmr hmr), PMF.pure_bind,
    famp_ev_seq, famp_w_mul I (by omega) hr hm hm (b gVt (by decide)) (b gJ (by decide)) (b gVJ (by decide)) hT
    (famp_dRR (by decide) hrm' hrm') (famp_dRR (by decide) hmm hrm'), PMF.pure_bind,
    famp_ev_seq, famp_w_mul I (by omega) hr hm hr (b gVt (by decide)) (b gJU (by decide)) (b gWi (by decide)) hT
    (famp_dRR (by decide) hrm' hrr) (famp_dRR (by decide) hmr hrr), PMF.pure_bind,
    famp_ev_seq, famp_w_idSub I (by omega) hr (b gWi (by decide)) (b gW (by decide)) hT
    (famp_dRR (by decide) hrr hrr), PMF.pure_bind,
    famp_ev_seq, famp_w_gj I (by omega) hr (b gW (by decide)) (b gWi (by decide)) (b gG1 (by decide))
    (b gG2 (by decide)) hT (famp_dRR (by decide) hrr hrr) (famp_dRR (by decide) hrr hrr) (famp_dRR (by decide) hrr hrr)
    (famp_dRR (by decide) hrr hrr) (famp_dRR (by decide) hrr hrr) (famp_dRR (by decide) hrr hrr) _ ?z1 ?z2, PMF.pure_bind,
    famp_ev_seq, famp_w_mul I (by omega) hm hr hr (b gJU (by decide)) (b gWi (by decide)) (b gT1 (by decide)) hT
    (famp_dRR (by decide) hmr hmr) (famp_dRR (by decide) hrr hmr), PMF.pure_bind,
    famp_ev_seq, famp_w_mul I (by omega) hm hr hm (b gT1 (by decide)) (b gVJ (by decide)) (b gY (by decide)) hT
    (famp_dRR (by decide) hmr hmm) (famp_dRR (by decide) hrm' hmm), PMF.pure_bind,
    famp_w_add I (by omega) hm hm (b gJ (by decide)) (b gY (by decide)) (b gZc (by decide)) hT
    (famp_dRR (by decide) hmm hmm) (famp_dRR (by decide) hmm hmm)]
  · simp (disch := first
      | exact famp_dRR (by decide) (by assumption) (by assumption)) only [rd_wr_same, rd_wr_disj, hU, hV, hJ, famp_memD]
  case z1 =>
    simp (disch := first
      | exact famp_dRR (by decide) (by assumption) (by assumption)) only [famp_ZOn_wr_iff]
    exact hG1
  case z2 =>
    simp (disch := first
      | exact famp_dRR (by decide) (by assumption) (by assumption)) only [famp_ZOn_wr_iff]
    exact hG2
theorem famp_Z (I : InversionOracle F) (ly : Lay) (rm : ℕ) (hrm : rm ∈ constRegs)
    (st : AS F) (m : ℕ) (hL : LayOK ly st) (hT : TZ 100 120 st) (hm : st.ireg rm = m) (M : ℤ → F) :
    evalA I (fampZ rm) { st with mem := M } = PMF.pure { st with mem := famp_zm ly m M } := by
  have hr : st.ireg rR = ly.r := by rw [hL.get _ famp_c_rR, env_rR]
  have p := famp_lt100 hrm
  have L := famp_lts
  have b := fun k (hk : k < 40) => famp_ireg_rB hL k hk
  rw [fampZ, famp_ev_seq, famp_w_zero I (by omega) hm hr (b gU (by decide)) hT, PMF.pure_bind,
    famp_ev_seq, famp_w_zero I (by omega) hr hm (b gVt (by decide)) hT, PMF.pure_bind,
    famp_ev_seq, famp_w_zero I (by omega) hm hm (b gY (by decide)) hT, PMF.pure_bind,
    famp_ev_seq, famp_w_zero I (by omega) hm hm (b gJ (by decide)) hT, PMF.pure_bind,
    famp_ev_seq, famp_w_zero I (by omega) hm hr (b gJU (by decide)) hT, PMF.pure_bind,
    famp_ev_seq, famp_w_zero I (by omega) hr hm (b gVJ (by decide)) hT, PMF.pure_bind,
    famp_ev_seq, famp_w_zero I (by omega) hr hr (b gW (by decide)) hT, PMF.pure_bind,
    famp_ev_seq, famp_w_zero I (by omega) hr hr (b gWi (by decide)) hT, PMF.pure_bind,
    famp_ev_seq, famp_w_zero I (by omega) hm hr (b gT1 (by decide)) hT, PMF.pure_bind,
    famp_w_zero I (by omega) hm hm (b gZc (by decide)) hT]
  rfl
end ZamirInversion581.Mult.ZI
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace ZamirInversion581.Mult.ZI
open ZamirInversion581.Mult ZamirInversion581.Mult.HL Matrix
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
theorem famp_LayOK_of {ly : Lay} {st : AS F} (h : LayOK ly st) (st' : AS F)
    (he : ∀ y, y < 100 → st'.ireg y = st.ireg y) : LayOK ly st' :=
  fun y hy => by rw [he y (famp_lt100 hy)]; exact h y hy
theorem famp_TZ_of {lo hi : ℕ} {st : AS F} (h : TZ lo hi st) (st' : AS F)
    (he : ∀ y, lo ≤ y → y < hi → st'.ireg y = st.ireg y ∧ st'.reg y = st.reg y) : TZ lo hi st' :=
  fun y h1 h2 => by rw [(he y h1 h2).1, (he y h1 h2).2]; exact h y h1 h2
theorem famp_w_chk (I : InversionOracle F) (ly : Lay) {rm rcnt sB sC rf : ℕ}
    (hp : rm < 100 ∧ rcnt < 100 ∧ sB < 100 ∧ sC < 100) (hrf : 125 ≤ rf ∧ rf < 150)
    {st : AS F} {m k : ℕ} {bB bC : ℤ} (hL : LayOK ly st) (hT : TZ 100 125 st)
    (hm : st.ireg rm = m) (hm2 : m ≤ 2 * ly.n)
    (hk : st.ireg rcnt = k) (hB : st.ireg sB = bB) (hC : st.ireg sC = bC)
    (hoB : Outside ly bB (m * m) chkRegions) (hoC : Outside ly bC (m * m) chkRegions) :
    ∀ M : ℤ → F, (∀ g ∈ chkRegions, famp_ZOn M (famp_bk ly g) ly.Z) →
    evalA I (checkIdB rm rcnt sB sC rf) { st with mem := M } =
      (freivId (rd m m M bB) (rd m m M bC) k).map fun b =>
        { st with ireg := (Function.update st.ireg rf (if b then 1 else 0)), mem := M } :=
  fun M hR => checkIdB_spec I ly rm rcnt sB sC rf hp hrf { st with mem := M } m k bB bC hL hT
    (fun g hg => famp_ZOn_RZ (hR g hg)) hm hm2 hk hB hC hoB hoC
theorem famp_Fin (I : InversionOracle F) (ly : Lay) (rm : ℕ) (hrm : rm ∈ constRegs)
    (st : AS F) (m : ℕ) (hL : LayOK ly st) (hT : TZ 100 120 st) (hm : st.ireg rm = m) (hm2 : m ≤ 2 * ly.n)
    (h125 : st.ireg 125 = 0) (h127 : st.ireg 127 = 0) (b : Bool) (M : ℤ → F) :
    evalA I (fampFin rm) { st with ireg := Function.update st.ireg 125 (if b then 1 else 0), mem := M } =
      PMF.pure (if b then
        { st with ireg := Function.update st.ireg 127 1, mem := famp_zm ly m (wr m m M (famp_bk ly gAO) (rd m m M (famp_bk ly gZc))) }
        else { st with mem := famp_zm ly m M }) := by
  have p := famp_lt100 hrm
  have L := famp_lts
  have hmm := (famp_sizes hm2).1
  have hOne : st.ireg rOne = 1 := by rw [hL.get _ famp_c_rOne, env_rOne]; rfl
  have hrm125 : rm ≠ 125 := by omega
  have hrm127 : rm ≠ 127 := by omega
  cases b
  · rw [fampFin, famp_ev_seq, famp_ev_ifLe, if_neg (by simp [Function.update_apply, hOne]), famp_ev_skip,
      PMF.pure_bind, famp_ev_seq, famp_ev_iset0, PMF.pure_bind]
    refine (famp_Z I ly rm hrm ⟨st.reg, Function.update (Function.update st.ireg 125
      (if false = true then 1 else 0)) 125 0, st.mem⟩ m ?_ ?_ ?_ M).trans ?_
    · exact famp_LayOK_of hL _ (fun y hy => by
        have : y ≠ 125 := by omega
        simp [Function.update_apply, this])
    · exact famp_TZ_of hT _ (fun y h1 h2 => by
        have : y ≠ 125 := by omega
        simp [Function.update_apply, this])
    · simp [Function.update_apply, hrm125, hm]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      congr 2
      funext y
      by_cases h : y = 125
      · subst h; simp [h125]
      · simp [Function.update_apply, h]
  · rw [fampFin, famp_ev_seq, famp_ev_ifLe, if_pos (by simp [Function.update_apply, hOne])]
    rw [famp_ev_seq, copyB_spec I _ _ _ _ (by omega) _ m m (famp_bk ly gZc) (famp_bk ly gAO) ?a1 ?a2 ?a3 ?a4 ?a5
      (famp_dRR (by decide) hmm hmm), PMF.pure_bind, famp_ev_iinc, PMF.pure_bind, famp_ev_seq, famp_ev_iset0,
      PMF.pure_bind]
    case a1 => simp [Function.update_apply, hrm125, hm]
    case a2 => simp [Function.update_apply, hrm125, hm]
    case a3 => exact famp_ireg_rB hL gZc (by decide)
    case a4 => exact famp_ireg_rB hL gAO (by decide)
    case a5 => exact famp_TZ_of hT _ (fun y h1 h2 => by
        have : y ≠ 125 := by omega
        simp [Function.update_apply, this])
    refine (famp_Z I ly rm hrm ⟨st.reg, Function.update (Function.update (Function.update st.ireg 125
      (if true = true then 1 else 0)) 127 (Function.update st.ireg 125 (if true = true then 1 else 0) 127 + 1)) 125 0,
      st.mem⟩ m ?_ ?_ ?_ _).trans ?_
    · exact famp_LayOK_of hL _ (fun y hy => by
        have : y ≠ 125 := by omega
        have : y ≠ 127 := by omega
        simp [Function.update_apply, *])
    · exact famp_TZ_of hT _ (fun y h1 h2 => by
        have : y ≠ 125 := by omega
        have : y ≠ 127 := by omega
        simp [Function.update_apply, *])
    · simp [Function.update_apply, hrm125, hrm127, hm]
    · simp only [↓reduceIte]
      congr 2
      funext y
      by_cases h : y = 125
      · subst h; simp [h125]
      · by_cases h' : y = 127
        · subst h'; simp [h127]
        · simp [Function.update_apply, h, h']
theorem famp_wr_comm_AO {ly : Lay} {a b m : ℕ} {base : ℤ} (hd : Disj base (a * b) (famp_bk ly gAO) (m * m))
    (mem : ℤ → F) (M : Matrix (Fin a) (Fin b) F) (W : Matrix (Fin m) (Fin m) F) :
    wr a b (wr m m mem (famp_bk ly gAO) W) base M = wr m m (wr a b mem base M) (famp_bk ly gAO) W :=
  famp_wr_comm hd mem M W
theorem famp_zm_AO (ly : Lay) (m : ℕ) (hm2 : m ≤ 2 * ly.n) (M : ℤ → F) (W : Matrix (Fin m) (Fin m) F) :
    famp_zm ly m (wr m m M (famp_bk ly gAO) W) = wr m m (famp_zm ly m M) (famp_bk ly gAO) W := by
  obtain ⟨hmm, hmr, hrm', hrr⟩ := famp_sizes hm2
  simp (disch := exact famp_dRR (by decide) (by assumption) (by assumption)) only [famp_zm, famp_wr_comm_AO]
theorem famp_step {a b : ℕ} {base x : ℤ} {mem : ℤ → F} {v : F}
    (hz : base ≤ x ∧ x < base + (a : ℤ) * b → (0 : F) = v)
    (hr : ¬ (base ≤ x ∧ x < base + (a : ℤ) * b) → mem x = v) : wr a b mem base 0 x = v := by
  rw [famp_wr_zero_apply]
  split_ifs with h
  · exact hz h
  · exact hr h
theorem famp_zm_restore (ly : Lay) (m : ℕ) (hm2 : m ≤ 2 * ly.n) (mem : ℤ → F)
    (hZ : ∀ k ∈ ampRegions, famp_ZOn mem (famp_bk ly k) ly.Z) (X : Matrix (Fin m) (Fin m) F)
    (U : Matrix (Fin m) (Fin ly.r) F) (Vt : Matrix (Fin ly.r) (Fin m) F) (J : Matrix (Fin m) (Fin m) F) :
    famp_zm ly m (famp_memD ly m (wr m m (famp_memA ly m mem X U Vt) (famp_bk ly gJ) J) U Vt J) = mem := by
  obtain ⟨hmm, hmr, hrm', hrr⟩ := famp_sizes hm2
  funext x
  unfold famp_zm
  refine famp_step (fun h => (famp_zon_app (hZ gZc (by decide)) h hmm).symm) (fun h1 => ?_)
  refine famp_step (fun h => (famp_zon_app (hZ gT1 (by decide)) h hmr).symm) (fun h2 => ?_)
  refine famp_step (fun h => (famp_zon_app (hZ gWi (by decide)) h hrr).symm) (fun h3 => ?_)
  refine famp_step (fun h => (famp_zon_app (hZ gW (by decide)) h hrr).symm) (fun h4 => ?_)
  refine famp_step (fun h => (famp_zon_app (hZ gVJ (by decide)) h hrm').symm) (fun h5 => ?_)
  refine famp_step (fun h => (famp_zon_app (hZ gJU (by decide)) h hmr).symm) (fun h6 => ?_)
  refine famp_step (fun h => (famp_zon_app (hZ gJ (by decide)) h hmm).symm) (fun h7 => ?_)
  refine famp_step (fun h => (famp_zon_app (hZ gY (by decide)) h hmm).symm) (fun h8 => ?_)
  refine famp_step (fun h => (famp_zon_app (hZ gVt (by decide)) h hrm').symm) (fun h9 => ?_)
  refine famp_step (fun h => (famp_zon_app (hZ gU (by decide)) h hmr).symm) (fun h10 => ?_)
  simp only [famp_memD, famp_memA]
  rw [famp_wr_out' h1, famp_wr_out' h8, famp_wr_out' h2, famp_wr_out' h3, famp_wr_out' h4, famp_wr_out' h3,
    famp_wr_out' h5, famp_wr_out' h6, famp_wr_out' h7, famp_wr_out' h8, famp_wr_out' h1, famp_wr_out' h9,
    famp_wr_out' h10]
theorem famp_w_query (I : InversionOracle F) (rm : ℕ) {st : AS F} {m : ℕ} (hm : st.ireg rm = m) :
    ∀ M : ℤ → F, evalA I (fampQ rm) { st with mem := M } =
      (I m (rd m m M (st.ireg (rB gY)))).map fun W => { st with mem := wr m m M (st.ireg (rB gJ)) W } :=
  fun M => famp_ev_query I rm (rB gY) (rB gJ) { st with mem := M } m hm
noncomputable def famp_post (st0 : AS F) (ly : Lay) (m : ℕ) (o : Option (Matrix (Fin m) (Fin m) F)) : AS F :=
  match o with
  | none => st0
  | some W => { st0 with ireg := Function.update st0.ireg 127 1, mem := wr m m st0.mem (famp_bk ly gAO) W }
theorem famp_trial (I : InversionOracle F) (ly : Lay) (rm ss : ℕ) (hrm : rm ∈ constRegs) (hss : ss ∈ constRegs)
    (st0 : AS F) (m : ℕ) (bs : ℤ) (hL : LayOK ly st0) (hT : TZ 100 125 st0) (h125 : st0.ireg 125 = 0)
    (h127 : st0.ireg 127 = 0) (hR : ∀ k ∈ ampRegions, RZ ly k st0) (hm : st0.ireg rm = m)
    (hm2 : m ≤ 2 * ly.n) (hs : st0.ireg ss = bs) (hO : Outside ly bs (m * m) ampRegions) :
    evalA I (fampTr rm ss) st0 = (ampTrial I m ly.r ly.d (rd m m st0.mem bs)).map (famp_post st0 ly m) := by
  obtain ⟨hmm, hmr, hrm', hrr⟩ := famp_sizes hm2
  have hZZ : ly.Z ≤ ly.Z := le_rfl
  have hT' : TZ 100 120 st0 := fun x h1 h2 => hT x h1 (by omega)
  have hZ : ∀ k ∈ ampRegions, famp_ZOn st0.mem (famp_bk ly k) ly.Z := fun k hk => famp_RZ_ZOn (hR k hk)
  have p := famp_lt100 hrm
  have q := famp_lt100 hss
  have L := famp_lts
  have hd : st0.ireg rD = ly.d := by rw [hL.get _ famp_c_rD, env_rD]
  rw [fampTr, famp_ev_seq, famp_A I ly rm ss hrm hss st0 m bs hL hT' hm hm2 hs hO, ampTrial, PMF.bind_bind,
    PMF.map_bind]
  congr 1; funext U
  rw [PMF.bind_map, PMF.map_bind]; congr 1; funext Vt
  rw [Function.comp_apply, famp_ev_seq, famp_w_query I rm hm]
  rw [famp_ireg_rB hL gY (by decide), famp_ireg_rB hL gJ (by decide)]
  have hY : rd m m (famp_memA ly m st0.mem (rd m m st0.mem bs) U Vt) (famp_bk ly gY) = rd m m st0.mem bs + U * Vt := by
    simp only [famp_memA, rd_wr_same]
  rw [hY, PMF.bind_map, PMF.map_bind]; congr 1; funext J
  rw [Function.comp_apply, famp_ev_seq, famp_D I ly rm hrm st0 m hL hT' hm hm2 U Vt J _ ?hU ?hV ?hJ ?hG1 ?hG2,
    PMF.pure_bind, famp_ev_seq, fampC, famp_w_chk I ly (by omega) (by omega) hL hT hm hm2 hd hs
    (famp_ireg_rB hL gZc (by decide)) ?hoB ?hoC _ ?hC, PMF.bind_map]
  · have hXD : rd m m (famp_memD ly m (wr m m (famp_memA ly m st0.mem (rd m m st0.mem bs) U Vt) (famp_bk ly gJ) J) U Vt J) bs =
        rd m m st0.mem bs := by
      simp (disch := first
        | exact famp_dXR1 hO (by decide) (by assumption)) only [rd_wr_disj, famp_memD, famp_memA]
    have hZD : rd m m (famp_memD ly m (wr m m (famp_memA ly m st0.mem (rd m m st0.mem bs) U Vt) (famp_bk ly gJ) J) U Vt J)
        (famp_bk ly gZc) = woodZ J U Vt := by
      simp only [famp_memD, rd_wr_same]; rfl
    rw [hXD, hZD, PMF.map_comp, famp_map_eq_bind]
    congr 1; funext b
    rw [Function.comp_apply, famp_Fin I ly rm hrm st0 m hL hT' hm hm2 h125 h127 b]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Function.comp_apply, famp_post]
      rw [famp_zm_restore ly m hm2 st0.mem hZ]
    · simp only [↓reduceIte, Function.comp_apply, famp_post]
      rw [hZD, famp_zm_AO ly m hm2, famp_zm_restore ly m hm2 st0.mem hZ]
  case hU =>
    simp (disch := first
      | exact famp_dRR (by decide) (by assumption) (by assumption)) only [rd_wr_same, rd_wr_disj, famp_memA]
  case hV =>
    simp (disch := first
      | exact famp_dRR (by decide) (by assumption) (by assumption)) only [rd_wr_same, rd_wr_disj, famp_memA]
  case hJ => exact rd_wr_same _ _ _ _ _
  case hG1 =>
    simp (disch := first
      | exact famp_dRR (by decide) (by assumption) (by assumption)) only [famp_ZOn_wr_iff, famp_memA]
    exact famp_ZOn_mono hrr (hZ gG1 (by decide))
  case hG2 =>
    simp (disch := first
      | exact famp_dRR (by decide) (by assumption) (by assumption)) only [famp_ZOn_wr_iff, famp_memA]
    exact famp_ZOn_mono hrr (hZ gG2 (by decide))
  case hoB =>
    intro k hk
    simp only [chkRegions, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> exact hO _ (by decide)
  case hoC =>
    intro k hk
    simp only [chkRegions, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> exact famp_dRR (by decide) hmm le_rfl
  case hC =>
    intro g hg
    simp only [chkRegions, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    all_goals
      simp (disch := first
        | exact famp_dRR (by decide) (by assumption) (by assumption)) only [famp_ZOn_wr_iff, famp_memD, famp_memA]
      exact hZ _ (by decide)
end ZamirInversion581.Mult.ZI
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace ZamirInversion581.Mult.ZI
open ZamirInversion581.Mult ZamirInversion581.Mult.HL Matrix
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
noncomputable def famp_E (st : AS F) (ly : Lay) (m : ℕ) (j : ℕ) (o : Option (Matrix (Fin m) (Fin m) F)) : AS F :=
  match o with
  | none => { st with ireg := Function.update st.ireg 126 (j : ℤ) }
  | some W => { st with ireg := Function.update (Function.update st.ireg 126 (j : ℤ)) 127 1,
                        mem := wr m m st.mem (famp_bk ly gAO) W }
theorem famp_loopA_succ (f : AS F → PMF (AS F)) (i k : ℕ) (s : AS F) :
    loopA f i (k + 1) s = (f s).bind fun t => loopA f i k { t with ireg := Function.update t.ireg i (t.ireg i + 1) } :=
  rfl
theorem famp_ampIter_succ (I : InversionOracle F) (m r d : ℕ) (X : Matrix (Fin m) (Fin m) F) (k : ℕ)
    (o : Option (Matrix (Fin m) (Fin m) F)) :
    ampIter I m r d X (k + 1) o = (if o.isSome then PMF.pure o else ampTrial I m r d X).bind (ampIter I m r d X k) :=
  rfl
theorem famp_incr (st : AS F) (ly : Lay) (m j : ℕ) (o : Option (Matrix (Fin m) (Fin m) F)) :
    { famp_E st ly m j o with ireg := Function.update (famp_E st ly m j o).ireg 126 ((famp_E st ly m j o).ireg 126 + 1) } = famp_E st ly m (j + 1) o := by
  cases o with
  | none =>
    simp only [famp_E, Function.update_self, Function.update_idem]; push_cast; rfl
  | some W =>
    simp only [famp_E]
    congr 1
    funext y
    by_cases h : y = 126
    · subst h; simp
    · by_cases h' : y = 127
      · subst h'; simp
      · simp [Function.update_apply, h, h']
theorem famp_post_E (st : AS F) (ly : Lay) (m j : ℕ) (o : Option (Matrix (Fin m) (Fin m) F)) :
    famp_post (famp_E st ly m j none) ly m o = famp_E st ly m j o := by
  cases o <;> rfl
theorem famp_loop (I : InversionOracle F) (ly : Lay) (rm ss : ℕ) (hrm : rm ∈ constRegs) (hss : ss ∈ constRegs)
    (st : AS F) (m : ℕ) (bs : ℤ) (hL : LayOK ly st) (hT : TZ 100 130 st)
    (hR : ∀ k ∈ ampRegions, RZ ly k st) (hm : st.ireg rm = m)
    (hm2 : m ≤ 2 * ly.n) (hs : st.ireg ss = bs) (hO : Outside ly bs (m * m) ampRegions) :
    ∀ (k j : ℕ) (o : Option (Matrix (Fin m) (Fin m) F)),
      loopA (evalA I (.ifLe 127 rZero (fampTr rm ss) .skip)) 126 k (famp_E st ly m j o) =
        (ampIter I m ly.r ly.d (rd m m st.mem bs) k o).map (famp_E st ly m (j + k)) := by
  have p := famp_lt100 hrm
  have q := famp_lt100 hss
  have h127 : st.ireg 127 = 0 := (hT 127 (by norm_num) (by norm_num)).1
  have h125 : st.ireg 125 = 0 := (hT 125 (by norm_num) (by norm_num)).1
  have hZero : st.ireg rZero = 0 := by rw [hL.get _ famp_c_rZero, env_rZero]; rfl
  intro k
  induction k with
  | zero =>
    intro j o
    show PMF.pure _ = (PMF.pure o).map _
    rw [PMF.pure_map]; rfl
  | succ k ih =>
    intro j o
    rw [famp_loopA_succ, famp_ampIter_succ, famp_ev_ifLe]
    cases o with
    | none =>
      have e0 : famp_E st ly m j none = { st with ireg := Function.update st.ireg 126 (j : ℤ) } := rfl
      rw [if_pos (by rw [e0]; simp [Function.update_apply, h127, hZero])]
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      rw [e0, famp_trial I ly rm ss hrm hss { st with ireg := Function.update st.ireg 126 (j : ℤ) } m bs
        (famp_LayOK_of hL _ (fun y hy => by (have : y ≠ 126 := by omega); simp [Function.update_apply, this]))
        (famp_TZ_of (fun x h1 h2 => hT x h1 (by omega) : TZ 100 125 st) _
          (fun y h1 h2 => by (have : y ≠ 126 := by omega); simp [Function.update_apply, this]))
        (by simp [Function.update_apply, h125]) (by simp [Function.update_apply, h127]) hR
        (by (have : rm ≠ 126 := by omega); simp [Function.update_apply, this, hm]) hm2
        (by (have : ss ≠ 126 := by omega); simp [Function.update_apply, this, hs]) hO, PMF.bind_map, PMF.map_bind]
      congr 1; funext o'
      rw [Function.comp_apply, ← e0, famp_post_E, famp_incr, ih, show j + 1 + k = j + (k + 1) by omega]
    | some W =>
      rw [if_neg (by simp [famp_E, Function.update_apply, hZero])]
      simp only [Option.isSome_some, ↓reduceIte]
      rw [famp_ev_skip, PMF.pure_bind, PMF.pure_bind, famp_incr, ih, show j + 1 + k = j + (k + 1) by omega]
theorem famp_main (I : InversionOracle F) (ly : Lay) (rm ss sd : ℕ) (hrm : rm ∈ constRegs)
    (hss : ss ∈ constRegs) (hsd : sd ∈ constRegs)
    (st : AS F) (m : ℕ) (bs bd : ℤ) (hL : LayOK ly st) (hT : TZ 100 130 st)
    (hR : ∀ k ∈ ampRegions, RZ ly k st) (hm : st.ireg rm = m) (hm2 : m ≤ 2 * ly.n)
    (hs : st.ireg ss = bs) (hd : st.ireg sd = bd)
    (hO : Outside ly bs (m * m) ampRegions) (hOd : Outside ly bd (m * m) ampRegions) :
    evalA I (fampProg rm ss sd) st =
      (ampOut I m ly.s ly.r ly.d (rd m m st.mem bs)).map fun W => { st with mem := wr m m st.mem bd W } := by
  have p := famp_lt100 hrm
  have r := famp_lt100 hsd
  have L := famp_lts
  have hmm := (famp_sizes hm2).1
  have h127 : st.ireg 127 = 0 := (hT 127 (by norm_num) (by norm_num)).1
  have h126 : st.ireg 126 = 0 := (hT 126 (by norm_num) (by norm_num)).1
  have hOne : st.ireg rOne = 1 := by rw [hL.get _ famp_c_rOne, env_rOne]; rfl
  have hT' : TZ 100 120 st := fun x h1 h2 => hT x h1 (by omega)
  have hS : (st.ireg rS).toNat = ly.s := by rw [hL.get _ famp_c_rS, env_rS]; simp
  have e0 : { st with ireg := Function.update st.ireg 126 0 } = famp_E st ly m 0 none := by
    simp [famp_E]
  rw [fampProg, famp_ev_seq, fampLoop, famp_ev_forUp, hS, e0,
    famp_loop I ly rm ss hrm hss st m bs hL hT hR hm hm2 hs hO ly.s 0 none, PMF.bind_map, ampOut,
    PMF.map_comp, famp_map_eq_bind]
  congr 1; funext o
  rw [Function.comp_apply, Nat.zero_add, Function.comp_apply]
  have hrm126 : rm ≠ 126 := by omega
  have hrm127 : rm ≠ 127 := by omega
  have hsd126 : sd ≠ 126 := by omega
  have hsd127 : sd ≠ 127 := by omega
  cases o with
  | none =>
    rw [fampE, famp_ev_seq, famp_ev_iset0, PMF.pure_bind, famp_ev_ifLe,
      if_neg (by simp [famp_E, Function.update_apply, hOne, h127])]
    rw [zeroB_spec I rm rm sd (by omega) _ m m bd ?q1 ?q2 ?q3 ?q4]
    · simp only [famp_E, Option.getD_none]
      congr 2
      funext y
      by_cases h : y = 126
      · subst h; simp [h126]
      · simp [Function.update_apply, h]
    case q1 => simp [famp_E, Function.update_apply, hrm126, hm]
    case q2 => simp [famp_E, Function.update_apply, hrm126, hm]
    case q3 => simp [famp_E, Function.update_apply, hsd126, hd]
    case q4 => exact famp_TZ_of hT' _ (fun y h1 h2 => by
      (have : y ≠ 126 := by omega); simp [famp_E, Function.update_apply, this])
  | some W =>
    rw [fampE, famp_ev_seq, famp_ev_iset0, PMF.pure_bind, famp_ev_ifLe,
      if_pos (by simp [famp_E, Function.update_apply, hOne])]
    rw [famp_ev_seq, copyB_spec I rm rm (rB gAO) sd (by omega) _ m m (famp_bk ly gAO) bd ?w1 ?w2 ?w3 ?w4 ?w5
      (famp_dXR2 hOd (by decide) hmm), PMF.pure_bind, famp_ev_seq,
      zeroB_spec I rm rm (rB gAO) (by omega) _ m m (famp_bk ly gAO) ?w6 ?w7 ?w8 ?w9, PMF.pure_bind, famp_ev_iset0]
    · simp only [famp_E, Option.getD_some]
      congr 2
      · funext y
        by_cases h : y = 126
        · subst h; simp [h126]
        · by_cases h' : y = 127
          · subst h'; simp [h127]
          · simp [Function.update_apply, h, h']
      · rw [rd_wr_same, famp_wr_comm (famp_dXR1 hOd (by decide) hmm), famp_wr_wr_same,
          famp_wr_zero_self (famp_ZOn_wr (famp_dXR2 hOd (by decide) hmm)
            (famp_ZOn_mono hmm (famp_RZ_ZOn (hR gAO (by decide)))))]
    case w1 => simp [famp_E, Function.update_apply, hrm126, hrm127, hm]
    case w2 => simp [famp_E, Function.update_apply, hrm126, hrm127, hm]
    case w3 => simp [famp_E, Function.update_apply]; exact famp_ireg_rB hL gAO (by decide)
    case w4 => simp [famp_E, Function.update_apply, hsd126, hsd127, hd]
    case w5 => exact famp_TZ_of hT' _ (fun y h1 h2 => by
      (have : y ≠ 126 := by omega); (have : y ≠ 127 := by omega); simp [famp_E, Function.update_apply, *])
    case w6 => simp [famp_E, Function.update_apply, hrm126, hrm127, hm]
    case w7 => simp [famp_E, Function.update_apply, hrm126, hrm127, hm]
    case w8 => simp [famp_E, Function.update_apply]; exact famp_ireg_rB hL gAO (by decide)
    case w9 => exact famp_TZ_of hT' _ (fun y h1 h2 => by
      (have : y ≠ 126 := by omega); (have : y ≠ 127 := by omega); simp [famp_E, Function.update_apply, *])
end ZamirInversion581.Mult.ZI
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ZamirInversion581.Mult.ZI
open ZamirInversion581.Mult ZamirInversion581.Mult.HL Matrix
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
noncomputable def ampCost (ly : Lay) (T : ℕ → ℝ) (m : ℕ) : ℝ :=
  ((ly.s : ℝ) + 1) * (T m + 10000 * (((m : ℝ) + 1) ^ 2 * ((ly.r : ℝ) + 1) + ((m : ℝ) + 1) * ((ly.r : ℝ) + 1) ^ 2
    + ((ly.r : ℝ) + 1) ^ 3 + ((ly.d : ℝ) + 1) * ((m : ℝ) + 1) ^ 2))
  + 10000 * (((2 * ly.n + ly.r : ℕ) : ℝ) + 1) ^ 2
noncomputable def ampB (rm ss sd : ℕ) : Stmt F := fampProg rm ss sd
theorem ampB_spec (I : InversionOracle F) (ly : Lay) (T : ℕ → ℝ) (hT : ∀ x, 0 ≤ T x) :
    InvSpec I (ampOracle I ly.s ly.r ly.d) ly T ampB (ampCost ly T) where
  spec := fun rm ss sd hrm hss hsd st m bs bd hL hT hR hm hm2 hs hd hO hOd _ =>
    famp_main I ly rm ss sd hrm hss hsd st m bs bd hL hT hR hm hm2 hs hd hO hOd
  wf := fun rm ss sd hrm hss hsd => fampProg_wf rm ss sd hrm hss hsd
  wI := fun rm ss sd => fampProg_wI rm ss sd
  okC := fun rm ss sd hrm hss hsd => fampProg_okC rm ss sd hrm hss hsd
  tub := fun rm ss sd hrm hss hsd => by
    have h := fampProg_tub (F := F) ly T hT rm ss sd hrm
    have hZ : (0 : ℝ) ≤ 10000 * (((2 * ly.n + ly.r : ℕ) : ℝ) + 1) ^ 2 := by positivity
    have hTm := hT (ly.env rm)
    unfold ampB ampCost
    unfold famp_P at h
    nlinarith
theorem ampB_tubS (ly : Lay) (T : ℕ → ℝ) (hT : ∀ x, 0 ≤ T x) (rm ss sd : ℕ) (hrm : rm ∈ constRegs)
    (hss : ss ∈ constRegs) (hsd : sd ∈ constRegs) :
    (ampB (F := F) rm ss sd).tub T ly.env ≤ (ly.s : ℝ) * T (ly.env rm) + ampCost ly (fun _ => 0) (ly.env rm) := by
  have h := fampProg_tub (F := F) ly T hT rm ss sd hrm
  have hZ : (0 : ℝ) ≤ 10000 * (((2 * ly.n + ly.r : ℕ) : ℝ) + 1) ^ 2 := by positivity
  unfold ampB ampCost
  unfold famp_P at h
  linarith
end ZamirInversion581.Mult.ZI
end

section
set_option autoImplicit false
namespace ZamirInversion581.Mult.ZI
open ZamirInversion581.Mult
theorem two_le_card (F : Type*) [Field F] [Fintype F] : (2 : ℝ) ≤ Fintype.card F := by
  have : 1 < Fintype.card F := Fintype.one_lt_card
  exact_mod_cast this
theorem amp_params (F : Type*) [Field F] [Fintype F] (ε : ℝ) (hε : 0 < ε) :
    (8 / ε) * Real.log (3 / (1 / 10 ^ 6)) ≤ ((120 * ⌈1 / ε⌉₊ : ℕ) : ℝ) ∧
    192 / (ε * (1 / 10 ^ 6)) ≤ (Fintype.card F : ℝ) ^ (2 * (Nat.log 4 (2 ^ 28 * ⌈1 / ε⌉₊) + 1)) ∧
    3 * ((120 * ⌈1 / ε⌉₊ : ℕ) : ℝ) / (1 / 10 ^ 6) ≤
      (Fintype.card F : ℝ) ^ (Nat.log 2 (2 ^ 29 * ⌈1 / ε⌉₊) + 1) := by
  set E := ⌈1 / ε⌉₊ with hE
  have hEge : 1 / ε ≤ (E : ℝ) := Nat.le_ceil _
  have hq := two_le_card F
  refine ⟨?_, ?_, ?_⟩
  · have h15 := log_3e6
    have hpos : 0 < 8 / ε := by positivity
    calc (8 / ε) * Real.log (3 / (1 / 10 ^ 6)) ≤ (8 / ε) * 15 := by gcongr
      _ = 120 * (1 / ε) := by ring
      _ ≤ 120 * (E : ℝ) := by gcongr
      _ = ((120 * E : ℕ) : ℝ) := by push_cast; ring
  · have h4 : 2 ^ 28 * E < 4 ^ (Nat.log 4 (2 ^ 28 * E) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have h4r : (2 : ℝ) ^ 28 * E < (4 : ℝ) ^ (Nat.log 4 (2 ^ 28 * E) + 1) := by exact_mod_cast h4
    have : (4 : ℝ) ^ (Nat.log 4 (2 ^ 28 * E) + 1) ≤ (Fintype.card F : ℝ) ^ (2 * (Nat.log 4 (2 ^ 28 * E) + 1)) := by
      rw [pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num]
      gcongr
    calc 192 / (ε * (1 / 10 ^ 6)) = 192000000 * (1 / ε) := by field_simp; norm_num
      _ ≤ 192000000 * (E : ℝ) := by gcongr
      _ ≤ 2 ^ 28 * E := by gcongr; norm_num
      _ ≤ _ := le_trans h4r.le this
  · have h2 : 2 ^ 29 * E < 2 ^ (Nat.log 2 (2 ^ 29 * E) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have h2r : (2 : ℝ) ^ 29 * E < (2 : ℝ) ^ (Nat.log 2 (2 ^ 29 * E) + 1) := by exact_mod_cast h2
    have : (2 : ℝ) ^ (Nat.log 2 (2 ^ 29 * E) + 1) ≤ (Fintype.card F : ℝ) ^ (Nat.log 2 (2 ^ 29 * E) + 1) := by
      gcongr
    calc 3 * ((120 * E : ℕ) : ℝ) / (1 / 10 ^ 6) = 360000000 * (E : ℝ) := by push_cast; ring
      _ ≤ 2 ^ 29 * E := by gcongr; norm_num
      _ ≤ _ := le_trans h2r.le this
theorem inverterSuccess_le_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (I : InversionOracle F) (m : ℕ) : inverterSuccess I m ≤ 1 := by
  unfold inverterSuccess unifMean
  have hc : (0 : ℝ) < Fintype.card (Matrix.GeneralLinearGroup (Fin m) F) := by
    exact_mod_cast Fintype.card_pos
  rw [div_le_one hc]
  calc (∑ Y : Matrix.GeneralLinearGroup (Fin m) F, ((I m (Y : Matrix (Fin m) (Fin m) F))
        ((Y⁻¹ : Matrix.GeneralLinearGroup (Fin m) F) : Matrix (Fin m) (Fin m) F)).toReal)
      ≤ ∑ _Y : Matrix.GeneralLinearGroup (Fin m) F, (1 : ℝ) := by
        gcongr with Y
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)
    _ = _ := by simp
end ZamirInversion581.Mult.ZI
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ZamirInversion581.Mult.ZI
open ZamirInversion581.Mult ZamirInversion581.Mult.HL
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
theorem ampCost_nonneg' (ly : Lay) (T : ℕ → ℝ) (hT : ∀ x, 0 ≤ T x) (m : ℕ) : 0 ≤ ampCost ly T m := by
  unfold ampCost; have := hT m; positivity
noncomputable def body25 : Stmt F := Stmt.ifLe rN rZero Stmt.skip (ampB rN rZero (rB gOut))
theorem n2_le_Z (ly : Lay) : ((ly.n : ℤ) * ly.n) ≤ ly.Z := by
  have := Z_ge ly; nlinarith [Int.natCast_nonneg ly.n]
theorem region_disj (ly : Lay) (k j : ℕ) (hkj : k ≠ j) (a b : ℕ) (ha : (a : ℤ) ≤ ly.Z)
    (hb : (b : ℤ) ≤ ly.Z) : Disj ((k : ℤ) * ly.Z) a ((j : ℤ) * ly.Z) b := by
  rcases Nat.lt_or_gt_of_ne hkj with h | h
  · left
    have : (k : ℤ) + 1 ≤ j := by exact_mod_cast h
    nlinarith [Int.natCast_nonneg ly.Z]
  · right
    have : (j : ℤ) + 1 ≤ k := by exact_mod_cast h
    nlinarith [Int.natCast_nonneg ly.Z]
theorem out25 (I : InversionOracle F) (ly : Lay) (hn : 1 ≤ ly.n) (args : List ℕ) (hl : args.length ≤ 10)
    (X : Matrix (Fin ly.n) (Fin ly.n) F) (k : ℕ) :
    (evalA I (body25 (F := F)) (setC ly (cfgSt (invInput ly.n args X)) k).toAS).map
        (fun a => readMat ly.n a.mem (a.ireg (rB gOut))) = ampOracle I ly.s ly.r ly.d ly.n X := by
  set st := (setC ly (cfgSt (invInput ly.n args X)) k).toAS with hst
  have hL := setC_LayOK ly (cfgSt (invInput ly.n args X)) k
  have hT := setC_TZ ly _ k (cfgSt_TZ (n := ly.n) (F := F) args (wr ly.n ly.n (fun _ => 0) 0 X) (by omega))
  have hmem : st.mem = (invInput ly.n args X).mem := rfl
  have hZ := n2_le_Z ly
  have hrN : st.ireg rN = ly.n := by rw [hL rN (by unfold constRegs; decide)]; simp [Lay.env, rN]
  have hr0 : st.ireg rZero = 0 := by rw [hL rZero (by unfold constRegs; decide)]; simp [Lay.env, rZero]
  have hro : st.ireg (rB gOut) = (gOut : ℤ) * ly.Z := by
    rw [hL (rB gOut) (by unfold constRegs rB gOut; decide)]; simp [Lay.env, rB, gOut]
  have hif : ¬ st.ireg rN ≤ st.ireg rZero := by rw [hrN, hr0]; omega
  have hev : evalA I (body25 (F := F)) st = evalA I (ampB rN rZero (rB gOut)) st := by
    simp only [body25, evalA, if_neg hif]
  have hinv := ampB_spec I ly (fun _ => 0) (fun _ => le_rfl)
  have hR : ∀ g ∈ ampRegions, RZ ly g st := by
    intro g hg
    apply RZ_of ly st _ g (by simp [ampRegions] at hg; omega)
    intro x hx; rw [hmem]; apply invInput_zero; right; nlinarith [Int.natCast_nonneg ly.n]
  have hsp := hinv.spec rN rZero (rB gOut) (by unfold constRegs; decide) (by unfold constRegs; decide)
    (by unfold constRegs rB gOut; decide) st ly.n 0 ((gOut : ℤ) * ly.Z) hL
    (fun x h1 h2 => hT x h1 (by omega)) hR hrN (by omega) hr0 hro
    (by
      intro g hg
      have hg1 : 1 ≤ g := by simp [ampRegions] at hg; omega
      left; push_cast
      have : (ly.Z : ℤ) ≤ (g : ℤ) * ly.Z := by
        have : (1 : ℤ) ≤ g := by exact_mod_cast hg1
        nlinarith [Int.natCast_nonneg ly.Z]
      linarith)
    (by
      intro g hg
      have hg37 : gOut ≠ g := by simp [ampRegions] at hg; unfold gOut; omega
      exact region_disj ly gOut g hg37 _ _ (by exact_mod_cast hZ) le_rfl)
    (by
      left; push_cast
      have : (ly.Z : ℤ) ≤ (gOut : ℤ) * ly.Z := by
        have h0 := Int.natCast_nonneg ly.Z
        simp only [gOut]; push_cast; linarith
      linarith)
  rw [hev, hsp, PMF.map_comp]
  have hf : ((fun a : AS F => readMat ly.n a.mem (a.ireg (rB gOut))) ∘
      fun W => { st with mem := wr ly.n ly.n st.mem ((gOut : ℤ) * ly.Z) W }) = id := by
    funext W
    simp only [Function.comp, id]
    rw [hro, readMat_eq, rd_wr_same]
  rw [hf, PMF.map_id, hmem, invInput_rd]
end ZamirInversion581.Mult.ZI
namespace ZamirInversion581.Mult.ZI
open ZamirInversion581.Mult ZamirInversion581.Mult.HL
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
theorem calls_le_total {n : ℕ} (T : ℕ → NNReal) (σ : Config n F) (m0 : ℕ) :
    (σ.ops : ℝ) + (σ.calls m0 : ℝ) * (T m0 : ℝ) ≤ totalTime T σ := by
  unfold totalTime
  gcongr
  by_cases h : m0 ∈ σ.calls.support
  · unfold Finsupp.sum
    exact Finset.single_le_sum (f := fun m => (σ.calls m : ℝ) * (T m : ℝ))
      (fun i _ => by positivity) h
  · rw [Finsupp.notMem_support_iff.mp h]; simp only [Nat.cast_zero, zero_mul]
    unfold Finsupp.sum; exact Finset.sum_nonneg (fun i _ => by positivity)
theorem ops_total {n : ℕ} (σ : Config n F) : totalTime (fun _ => 0) σ = σ.ops := by
  simp [totalTime]
theorem nat_le_of_mul (c a : ℕ) (K B : ℝ) (hB : 0 ≤ B) (hBK : B < K)
    (h : (c : ℝ) * K ≤ (a : ℝ) * K + B) : c ≤ a := by
  by_contra hca
  push Not at hca
  have : (a : ℝ) + 1 ≤ c := by exact_mod_cast hca
  have hK : 0 < K := lt_of_le_of_lt hB hBK
  nlinarith
theorem l25_real (n s r d k : ℝ) (hn : 1 ≤ n) (hs : 1 ≤ s) (hr : 1 ≤ r) (hd : 1 ≤ d)
    (hk : k ≤ 100000 * (n + r + 1)) :
    k + (2 + s * 0 + ((s + 1) * (0 + 10000 * ((n + 1) ^ 2 * (r + 1) + (n + 1) * (r + 1) ^ 2 +
      (r + 1) ^ 3 + (d + 1) * (n + 1) ^ 2)) + 10000 * ((2 * n + r) + 1) ^ 2)) + 1 ≤
      1000000 * s * (1 + n ^ 2 * r + n * r ^ 2 + r ^ 3 + d * n ^ 2) := by
  set W := 1 + n ^ 2 * r + n * r ^ 2 + r ^ 3 + d * n ^ 2 with hW
  have hn2 : 0 ≤ n ^ 2 * r := by positivity
  have h1 : (n + 1) ^ 2 * (r + 1) ≤ 8 * (n ^ 2 * r) := by
    have : (n + 1) ^ 2 ≤ 4 * n ^ 2 := by nlinarith
    have : r + 1 ≤ 2 * r := by linarith
    calc (n + 1) ^ 2 * (r + 1) ≤ (4 * n ^ 2) * (2 * r) := by gcongr
      _ = 8 * (n ^ 2 * r) := by ring
  have h2 : (n + 1) * (r + 1) ^ 2 ≤ 8 * (n * r ^ 2) := by
    calc (n + 1) * (r + 1) ^ 2 ≤ (2 * n) * (2 * r) ^ 2 := by gcongr <;> linarith
      _ = 8 * (n * r ^ 2) := by ring
  have h3 : (r + 1) ^ 3 ≤ 8 * r ^ 3 := by
    calc (r + 1) ^ 3 ≤ (2 * r) ^ 3 := by gcongr; linarith
      _ = 8 * r ^ 3 := by ring
  have h4 : (d + 1) * (n + 1) ^ 2 ≤ 8 * (d * n ^ 2) := by
    calc (d + 1) * (n + 1) ^ 2 ≤ (2 * d) * (2 * n) ^ 2 := by gcongr <;> linarith
      _ = 8 * (d * n ^ 2) := by ring
  have hQ : (n + 1) ^ 2 * (r + 1) + (n + 1) * (r + 1) ^ 2 + (r + 1) ^ 3 + (d + 1) * (n + 1) ^ 2 ≤ 8 * W := by
    rw [hW]; linarith
  have hnr : n ≤ n ^ 2 * r := by nlinarith
  have hr3 : r ≤ r ^ 3 := by nlinarith
  have hr2 : r ^ 2 ≤ r ^ 3 := by nlinarith
  have hn2r : n ^ 2 ≤ n ^ 2 * r := by nlinarith
  have hZ : ((2 * n + r) + 1) ^ 2 ≤ 18 * W := by
    have : ((2 * n + r) + 1) ^ 2 ≤ 2 * (3 * n) ^ 2 + 2 * (2 * r) ^ 2 := by
      nlinarith [sq_nonneg (3 * n - 2 * r)]
    rw [hW]; nlinarith
  have hnr2 : 0 ≤ n * r ^ 2 := by positivity
  have hr30 : 0 ≤ r ^ 3 := by positivity
  have hdn : 0 ≤ d * n ^ 2 := by positivity
  have hW1 : 1 ≤ W := by rw [hW]; linarith
  have hkW : k ≤ 300000 * W := by rw [hW]; linarith
  have hsW : W ≤ s * W := le_mul_of_one_le_left (by linarith) hs
  have hA : (s + 1) * (0 + 10000 * ((n + 1) ^ 2 * (r + 1) + (n + 1) * (r + 1) ^ 2 +
      (r + 1) ^ 3 + (d + 1) * (n + 1) ^ 2)) ≤ (2 * s) * (10000 * (8 * W)) := by
    gcongr
    · linarith
    · linarith
  have e2 : (2 * s) * (10000 * (8 * W)) = 160000 * (s * W) := by ring
  rw [mul_zero, add_zero]
  linarith
end ZamirInversion581.Mult.ZI
namespace ZamirInversion581.Mult.ZI
open ZamirInversion581.Mult ZamirInversion581.Mult.HL
noncomputable def ind (m0 : ℕ) (K : ℝ) : ℕ → NNReal := fun m => if m = m0 then K.toNNReal else 0
theorem ind_self (m0 : ℕ) (K : ℝ) (hK : 0 ≤ K) : (ind m0 K m0 : ℝ) = K := by
  simp [ind, hK]
theorem ind_ne (m0 m : ℕ) (K : ℝ) (h : m ≠ m0) : (ind m0 K m : ℝ) = 0 := by
  simp [ind, h]
theorem l25_thm :
    ∃ c : ℝ, 0 < c ∧
      ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F],
        ∃ P : Program F,
          ∀ (n : ℕ) (ε δ : ℝ) (I : InversionOracle F) (s r d : ℕ),
            0 < ε → 0 < δ → δ < 1 / 2 →
            (8 / ε) * Real.log (3 / δ) ≤ (s : ℝ) →
            192 / (ε * δ) ≤ (Fintype.card F : ℝ) ^ (2 * r) →
            3 * (s : ℝ) / δ ≤ (Fintype.card F : ℝ) ^ d →
            ε ≤ inverterSuccess I n →
            ∃ N : ℕ,
              (∀ X : Matrix (Fin n) (Fin n) F,
                ∀ σ ∈ (run n I P N (invInput n [n, s, r, d] X)).support,
                  σ.status ≠ .running ∧
                  σ.calls n ≤ s ∧
                  (∀ m, m ≠ n → σ.calls m = 0) ∧
                  (σ.ops : ℝ) ≤ c * (s : ℝ) *
                    (1 + (n : ℝ) ^ 2 * r + (n : ℝ) * (r : ℝ) ^ 2 + (r : ℝ) ^ 3 +
                      (d : ℝ) * (n : ℝ) ^ 2)) ∧
              1 - δ ≤ unifMean fun X : Matrix.GeneralLinearGroup (Fin n) F =>
                outputProb n I P (invInput n [n, s, r, d] (X : Matrix (Fin n) (Fin n) F)) N
                  ((X⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F) := by
  refine ⟨10 ^ 6, by norm_num, ?_⟩
  intro F _ _ _
  refine ⟨mkProg (Stmt.seq prol25 body25) (rB gOut), ?_⟩
  intro n ε δ I s r d hε hδ hδ2 hs hr hd hI
  have hε1 : ε ≤ 1 := le_trans hI (inverterSuccess_le_one I n)
  have hq := two_le_card F
  have hs1 : 1 ≤ s := by
    have hl : 0 < Real.log (3 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ]; linarith)
    have : (0 : ℝ) < s := lt_of_lt_of_le (by positivity) hs
    exact_mod_cast this
  have hr1 : 1 ≤ r := by
    by_contra h0
    have : r = 0 := by omega
    rw [this, mul_zero, pow_zero, div_le_one (by positivity)] at hr
    nlinarith
  have hd1 : 1 ≤ d := by
    by_contra h0
    have : d = 0 := by omega
    rw [this, pow_zero, div_le_one hδ] at hd
    have : (1 : ℝ) ≤ s := by exact_mod_cast hs1
    linarith
  set ly := lay25 n s r d with hly
  set kb := ⌈(100000 : ℝ) * ((n : ℝ) + r + 1)⌉₊ with hkb
  set R := ampCost ly (fun _ => 0) n with hR
  have hR0 : 0 ≤ R := ampCost_nonneg' ly _ (fun _ => le_rfl) n
  set bt : (ℕ → ℝ) → ℝ := fun T => if n = 0 then 1 else 2 + s * T n + R with hbt
  have hinv0 := ampB_spec I ly (fun _ => 0) (fun _ => le_rfl)
  have key : ∀ X : Matrix (Fin n) (Fin n) F, ∃ k : ℕ, (k : ℝ) ≤ 100000 * ((n : ℝ) + r + 1) ∧
      (∀ T : ℕ → NNReal, AllRunsHaltWithin n I (mkProg (Stmt.seq prol25 body25) (rB gOut))
        (invInput n [n, s, r, d] X) (asmN (prol25 (F := F)) (body25 (F := F)) kb (bt (fun _ => 1))) T
        (totalTime T (invInput n [n, s, r, d] X) + k + bt (fun m => (T m : ℝ)) + 1)) ∧
      ∀ x, outputProb n I (mkProg (Stmt.seq prol25 body25) (rB gOut)) (invInput n [n, s, r, d] X)
        (asmN (prol25 (F := F)) (body25 (F := F)) kb (bt (fun _ => 1))) x =
        ((evalA I body25 (setC ly (cfgSt (invInput n [n, s, r, d] X)) k).toAS).map
          (fun a => readMat n a.mem (a.ireg (rB gOut))) x).toReal := by
    intro X
    set σ0 := invInput n [n, s, r, d] X with hσ0
    have h0 : (cfgSt σ0).ireg 0 = n := by simp [hσ0, cfgSt, invInput, initConfig]
    have h1 : (cfgSt σ0).ireg 1 = s := by simp [hσ0, cfgSt, invInput, initConfig]
    have h2 : (cfgSt σ0).ireg 2 = r := by simp [hσ0, cfgSt, invInput, initConfig]
    have h3 : (cfgSt σ0).ireg 3 = d := by simp [hσ0, cfgSt, invInput, initConfig]
    obtain ⟨k, hk, hprol⟩ := prol25_spec I (cfgSt σ0) n s r d h0 h1 h2 h3
      (cfgSt_constZero [n, s, r, d] _ (by simp)) (cfgSt_TZ [n, s, r, d] _ (by simp))
    have hkk : k ≤ kb := by
      have h2 : (k : ℝ) ≤ (kb : ℝ) := by rw [hkb]; exact hk.trans (Nat.le_ceil _)
      exact_mod_cast h2
    set st1 := setC ly (cfgSt σ0) k with hst1
    have hC := setC_const ly (cfgSt σ0) k
    have hrN : st1.ireg rN = n := by
      rw [hC rN (by unfold constRegs; decide)]; simp [Lay.env, rN, hly, lay25]
    have hr0 : st1.ireg rZero = 0 := by
      rw [hC rZero (by unfold constRegs; decide)]; simp [Lay.env, rZero]
    have hcost : ∀ T : ℕ → ℝ, (∀ x, 0 ≤ T x) → ∀ τ ∈ (eval I body25 st1).support,
        tt T τ ≤ tt T st1 + bt T := by
      intro T hT τ hτ
      rcases Nat.eq_zero_or_pos n with hn0 | hn0
      · have hle : st1.ireg rN ≤ st1.ireg rZero := by rw [hrN, hr0, hn0]; simp
        simp only [body25, eval, if_pos hle, PMF.support_pure, Set.mem_singleton_iff] at hτ
        subst hτ
        simp only [hbt, if_pos hn0]
        simp [tt, St.addOps]; linarith
      · have hwb : (body25 (F := F)).WF := ⟨trivial, hinv0.wf _ _ _ (by unfold constRegs; decide)
          (by unfold constRegs; decide) (by unfold constRegs rB gOut; decide)⟩
        have hok : (body25 (F := F)).OkC constRegs := ⟨trivial, hinv0.okC _ _ _ (by unfold constRegs; decide)
          (by unfold constRegs; decide) (by unfold constRegs rB gOut; decide)⟩
        refine struct_cost I body25 ly st1 hC hwb hok bt ?_ T hT τ hτ
        intro T' hT'
        have h := ampB_tubS (F := F) ly T' hT' rN rZero (rB gOut) (by unfold constRegs; decide)
          (by unfold constRegs; decide) (by unfold constRegs rB gOut; decide)
        have hen : ly.env rN = n := by simp [Lay.env, rN, hly, lay25]
        rw [hen] at h
        have hls : (ly.s : ℝ) = s := by simp [hly, lay25]
        rw [hls] at h
        have hpos : (0 : ℝ) ≤ (s : ℝ) * T' n + R := by
          have := hT' n
          have : (0 : ℝ) ≤ (s : ℝ) * T' n := by positivity
          linarith
        simp only [body25, Stmt.tub, hbt, if_neg (by omega : ¬ n = 0)]
        have hm : max 0 ((ampB (F := F) rN rZero (rB gOut)).tub T' ly.env) ≤ (s : ℝ) * T' n + R :=
          max_le hpos (by rw [hR]; linarith)
        linarith
    obtain ⟨hN1, hN2⟩ := assemble2 n I prol25 body25 (rB gOut) σ0 rfl rfl ly k kb hkk prol25_wf
      (by
        rcases Nat.eq_zero_or_pos n with _ | _ <;>
        exact ⟨trivial, hinv0.wf _ _ _ (by unfold constRegs; decide)
          (by unfold constRegs; decide) (by unfold constRegs rB gOut; decide)⟩)
      hprol bt hcost
    exact ⟨k, hk, hN1, hN2⟩
  refine ⟨asmN (prol25 (F := F)) (body25 (F := F)) kb (bt (fun _ => 1)), ?_, ?_⟩
  · intro X σ hσ
    obtain ⟨k, hk, hN1, -⟩ := key X
    have h00 : totalTime (fun _ => (0 : NNReal)) (invInput n [n, s, r, d] X) = 0 := by
      simp [totalTime, invInput, initConfig]
    have hb : ∀ T : ℕ → NNReal, totalTime T σ ≤ k + bt (fun m => (T m : ℝ)) + 1 := by
      intro T
      have h := (hN1 T σ hσ).2
      have : totalTime T (invInput n [n, s, r, d] X) = 0 := by simp [totalTime, invInput, initConfig]
      linarith
    have hops0 : (0 : ℝ) ≤ σ.ops := Nat.cast_nonneg _
    refine ⟨(hN1 0 σ hσ).1, ?_, ?_, ?_⟩
    · set Kc : ℝ := (k : ℝ) + 4 + R with hKc
      have hKc0 : 0 ≤ Kc := by positivity
      have h := calls_le_total (ind n Kc) σ n
      have hb' := hb (ind n Kc)
      rw [ind_self n Kc hKc0] at h
      have hbt' : bt (fun m => (ind n Kc m : ℝ)) ≤ 2 + s * Kc + R := by
        show (if n = 0 then 1 else 2 + s * (ind n Kc n : ℝ) + R) ≤ 2 + s * Kc + R
        rw [ind_self n Kc hKc0]
        split_ifs
        · have : (0 : ℝ) ≤ s * Kc := by positivity
          linarith
        · exact le_rfl
      refine nat_le_of_mul _ _ Kc ((k : ℝ) + 3 + R) (by positivity) (by linarith) ?_
      linarith
    · intro m hm
      set Kc : ℝ := (k : ℝ) + 4 + R with hKc
      have hKc0 : 0 ≤ Kc := by positivity
      have h := calls_le_total (ind m Kc) σ m
      have hb' := hb (ind m Kc)
      rw [ind_self m Kc hKc0] at h
      have hbt' : bt (fun x => (ind m Kc x : ℝ)) ≤ 2 + R := by
        show (if n = 0 then 1 else 2 + s * (ind m Kc n : ℝ) + R) ≤ 2 + R
        rw [ind_ne m n Kc (Ne.symm hm)]
        split_ifs
        · linarith
        · simp
      have := nat_le_of_mul (σ.calls m) 0 Kc ((k : ℝ) + 3 + R) (by positivity) (by linarith)
        (by push_cast; linarith)
      omega
    · have h := hb (fun _ => 0)
      rw [ops_total] at h
      have hk' : (k : ℝ) ≤ 100000 * ((n : ℝ) + r + 1) := hk
      have hsr : (1 : ℝ) ≤ s := by exact_mod_cast hs1
      have hrr : (1 : ℝ) ≤ r := by exact_mod_cast hr1
      have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd1
      rcases Nat.eq_zero_or_pos n with hn0 | hn0
      · have hb0 : bt (fun _ => ((0 : NNReal) : ℝ)) = 1 := by
          show (if n = 0 then (1 : ℝ) else _) = 1
          rw [if_pos hn0]
        rw [hb0] at h
        subst hn0
        have h3 : (r : ℝ) ≤ (r : ℝ) ^ 3 := le_self_pow₀ hrr (by norm_num)
        have h4 : (r : ℝ) ^ 3 ≤ s * (r : ℝ) ^ 3 := le_mul_of_one_le_left (by positivity) hsr
        simp only [Nat.cast_zero] at hk' ⊢
        norm_num
        nlinarith
      · have hb0 : bt (fun _ => ((0 : NNReal) : ℝ)) = 2 + s * 0 + R := by
          show (if n = 0 then (1 : ℝ) else _) = _
          rw [if_neg (by omega)]; simp
        rw [hb0] at h
        have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn0
        have hl := l25_real n s r d k hnr hsr hrr hdr hk'
        have hRe : R = ((s : ℝ) + 1) * (0 + 10000 * (((n : ℝ) + 1) ^ 2 * ((r : ℝ) + 1) +
            ((n : ℝ) + 1) * ((r : ℝ) + 1) ^ 2 + ((r : ℝ) + 1) ^ 3 + ((d : ℝ) + 1) * ((n : ℝ) + 1) ^ 2)) +
            10000 * ((2 * (n : ℝ) + r) + 1) ^ 2 := by
          simp only [hR, ampCost, hly, lay25]; push_cast; ring
        rw [hRe] at h
        linarith
  ·
    have hsum : (unifMean fun X : Matrix.GeneralLinearGroup (Fin n) F =>
        outputProb n I (mkProg (Stmt.seq prol25 body25) (rB gOut))
          (invInput n [n, s, r, d] (X : Matrix (Fin n) (Fin n) F)) (asmN (prol25 (F := F)) (body25 (F := F)) kb (bt (fun _ => 1)))
          ((X⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F)) =
        unifMean fun X : Matrix.GeneralLinearGroup (Fin n) F =>
          (if n = 0 then 1 else (ampOracle I s r d n (X : Matrix (Fin n) (Fin n) F)
            ((X⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F)).toReal) := by
      unfold unifMean
      congr 1
      apply Finset.sum_congr rfl
      intro X _
      obtain ⟨k, -, -, hN2⟩ := key (X : Matrix (Fin n) (Fin n) F)
      beta_reduce
      rw [hN2]
      rcases Nat.eq_zero_or_pos n with hn0 | hn0
      · rw [if_pos hn0]
        subst hn0
        have hle : (setC ly (cfgSt (invInput 0 [0, s, r, d] (X : Matrix (Fin 0) (Fin 0) F))) k).toAS.ireg rN ≤
            (setC ly (cfgSt (invInput 0 [0, s, r, d] (X : Matrix (Fin 0) (Fin 0) F))) k).toAS.ireg rZero := by
          have hC := setC_const ly (cfgSt (invInput 0 [0, s, r, d] (X : Matrix (Fin 0) (Fin 0) F))) k
          show (setC ly (cfgSt (invInput 0 [0, s, r, d] (X : Matrix (Fin 0) (Fin 0) F))) k).ireg rN ≤
            (setC ly (cfgSt (invInput 0 [0, s, r, d] (X : Matrix (Fin 0) (Fin 0) F))) k).ireg rZero
          rw [hC rN (by unfold constRegs; decide), hC rZero (by unfold constRegs; decide)]
          simp [Lay.env, rN, rZero, hly, lay25]
        simp only [body25, evalA, if_pos hle, PMF.pure_map]
        rw [PMF.pure_apply, if_pos (Subsingleton.elim _ _)]
        simp
      · rw [if_neg (by omega)]
        have := out25 I ly hn0 [n, s, r, d] (by simp) (X : Matrix (Fin n) (Fin n) F) k
        rw [show (PMF.map (fun a => readMat n a.mem (a.ireg (rB gOut)))
          (evalA I body25 (setC ly (cfgSt (invInput n [n, s, r, d] (X : Matrix (Fin n) (Fin n) F))) k).toAS))
          = _ from this]
        rfl
    rw [hsum]
    rcases Nat.eq_zero_or_pos n with hn0 | hn0
    · simp only [if_pos hn0]
      unfold unifMean
      have hc : (0 : ℝ) < Fintype.card (Matrix.GeneralLinearGroup (Fin n) F) := by
        exact_mod_cast Fintype.card_pos
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, div_self hc.ne']
      linarith
    · simp only [if_neg (by omega : ¬ n = 0)]
      obtain ⟨_, _, _⟩ := (⟨hs, hr, hd⟩ : _ ∧ _ ∧ _)
      exact amp_success I n ε δ s r d hε hδ hδ2 hs hr hd hI
end ZamirInversion581.Mult.ZI
end


