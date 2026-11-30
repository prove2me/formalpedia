-- Prove2me | Definitions.hex_af.hex_bb.Def_ZI581_OUTA1
-- name    : ZI581_OUTA1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T05:47:30.009049+00:00
-- url     : https://prove2.me/theorems/afbb9771-341a-4516-8555-e84eb76bf831
-- title:
--   Zamir reduction library: OUTA1
-- statement:
--   Library chunk with probability tools (expectations of finite PMFs, verified-trial loops, Freivalds' test) and the ideal-execution identity and Lemma 2.2 of Section 2.1.
-- source:
--   Or Zamir, Worst-Case to Average-Case Reductions for Basic Linear Algebra (STOC 2027 submission #581), Section 2 (Proposition 2.1, Lemmas 2.2-2.5, Theorem 1.1)

import Mathlib
import Definitions.hex_ea.hex_8a.Def_ZamirInversion581_Mult_Inverter
import Definitions.hex_04.hex_88.Def_ZamirInversion581_Mult_SchurExecution
import Definitions.hex_1c.hex_c7.Def_ZamirInversion581_Mult_Uniform
import Definitions.hex_75.hex_e7.Def_ZI581_HL

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ZamirInversion581.Mult.ZI.FAO
open ZamirInversion581.Mult ZamirInversion581.Mult.ZI Matrix
noncomputable def Ex {α : Type*} [Fintype α] (p : PMF α) (g : α → ℝ) : ℝ := ∑ a, (p a).toReal * g a
section Ex
variable {α β : Type*} [Fintype α] [Fintype β]
lemma sum_toReal (p : PMF α) : ∑ a, (p a).toReal = 1 := by
  have h := PMF.tsum_coe p
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top p a), h]
  simp
lemma bind_toReal (p : PMF α) (f : α → PMF β) (b : β) :
    ((p.bind f) b).toReal = ∑ a, (p a).toReal * (f a b).toReal := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun a _ =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  simp [ENNReal.toReal_mul]
lemma Ex_bind (p : PMF α) (f : α → PMF β) (g : β → ℝ) :
    Ex (p.bind f) g = Ex p (fun a => Ex (f a) g) := by
  unfold Ex
  simp_rw [bind_toReal, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
lemma Ex_pure (a : α) (g : α → ℝ) : Ex (PMF.pure a) g = g a := by
  classical
  unfold Ex
  rw [Finset.sum_eq_single a]
  · simp [PMF.pure_apply]
  · intro b _ hb; simp [PMF.pure_apply, hb]
  · simp
lemma Ex_map (p : PMF α) (h : α → β) (g : β → ℝ) : Ex (p.map h) g = Ex p (fun a => g (h a)) := by
  rw [PMF.map, Ex_bind]
  simp [Ex_pure]
lemma Ex_mono (p : PMF α) {g g' : α → ℝ} (h : ∀ a, g a ≤ g' a) : Ex p g ≤ Ex p g' :=
  Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg
lemma Ex_const (p : PMF α) (c : ℝ) : Ex p (fun _ => c) = c := by
  unfold Ex
  rw [← Finset.sum_mul, sum_toReal, one_mul]
lemma Ex_add (p : PMF α) (g h : α → ℝ) : Ex p (fun a => g a + h a) = Ex p g + Ex p h := by
  unfold Ex
  simp [mul_add, Finset.sum_add_distrib]
lemma Ex_sub (p : PMF α) (g h : α → ℝ) : Ex p (fun a => g a - h a) = Ex p g - Ex p h := by
  unfold Ex
  simp [mul_sub, Finset.sum_sub_distrib]
lemma Ex_mul_left (p : PMF α) (c : ℝ) (g : α → ℝ) : Ex p (fun a => c * g a) = c * Ex p g := by
  unfold Ex
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by ring
lemma Ex_nonneg (p : PMF α) {g : α → ℝ} (h : ∀ a, 0 ≤ g a) : 0 ≤ Ex p g :=
  Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg (h a)
lemma Ex_single (p : PMF α) {g : α → ℝ} (h : ∀ a, 0 ≤ g a) (x : α) :
    (p x).toReal * g x ≤ Ex p g :=
  Finset.single_le_sum (f := fun a => (p a).toReal * g a)
    (fun a _ => mul_nonneg ENNReal.toReal_nonneg (h a)) (Finset.mem_univ x)
lemma Ex_uniform [Nonempty α] (g : α → ℝ) :
    Ex (PMF.uniformOfFintype α) g = (∑ a, g a) / (Fintype.card α : ℝ) := by
  unfold Ex
  simp [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ← Finset.mul_sum, div_eq_inv_mul]
lemma Ex_ind [DecidableEq α] (p : PMF α) (x : α) :
    Ex p (fun a => if a = x then 1 else 0) = (p x).toReal := by
  unfold Ex
  simp
end Ex
noncomputable def iterG {M : Type*} (T : PMF (Option M)) : ℕ → Option M → PMF (Option M)
  | 0, o => PMF.pure o
  | k + 1, o => (if o.isSome then PMF.pure o else T).bind (iterG T k)
lemma iterG_some {M : Type*} (T : PMF (Option M)) (k : ℕ) (x : M) :
    iterG T k (some x) = PMF.pure (some x) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [iterG, ih]
lemma iterG_none_succ {M : Type*} (T : PMF (Option M)) (k : ℕ) :
    iterG T (k + 1) none = T.bind (iterG T k) := by
  simp [iterG]
section Ind
variable {M : Type*} [DecidableEq M]
def indT (t : M) (o : Option M) : ℝ := if o = some t then 1 else 0
def indN (o : Option M) : ℝ := if o = none then 1 else 0
def indB (t : M) : Option M → ℝ
  | none => 0
  | some P => if P = t then 0 else 1
lemma ind_sum (t : M) (o : Option M) : indT t o + indN o + indB t o = 1 := by
  cases o with
  | none => simp [indT, indN, indB]
  | some P => by_cases h : P = t <;> simp [indT, indN, indB, h]
lemma indB_nonneg (t : M) (o : Option M) : 0 ≤ indB t o := by
  cases o with
  | none => simp [indB]
  | some P => by_cases h : P = t <;> simp [indB, h]
lemma indN_nonneg (o : Option M) : 0 ≤ indN o := by
  unfold indN; split_ifs <;> norm_num
lemma indT_nonneg (t : M) (o : Option M) : 0 ≤ indT t o := by
  unfold indT; split_ifs <;> norm_num
variable [Fintype M]
lemma iter_main (T : PMF (Option M)) (t : M) (cn ε : ℝ) (hcn0 : 0 ≤ cn) (hcn1 : cn ≤ 1)
    (hN : Ex T indN ≤ cn) (hB : Ex T (indB t) ≤ ε) (k : ℕ) :
    1 - cn ^ k - k * ε ≤ Ex (iterG T k none) (indT t) := by
  have hε : 0 ≤ ε := le_trans (Ex_nonneg T (indB_nonneg t)) hB
  have hN0 : 0 ≤ Ex T indN := Ex_nonneg T indN_nonneg
  have hpart : Ex T (indT t) = 1 - Ex T indN - Ex T (indB t) := by
    have h1 := Ex_const T 1
    have h2 : Ex T (fun o => indT t o + indN o + indB t o) = 1 := by
      simp only [ind_sum]; exact h1
    rw [Ex_add, Ex_add] at h2
    linarith
  induction k with
  | zero => simp [iterG, Ex_pure, indT]
  | succ k ih =>
    rw [iterG_none_succ, Ex_bind]
    set c := 1 - cn ^ k - k * ε with hc
    have hpt : ∀ o, indT t o + c * indN o ≤ Ex (iterG T k o) (indT t) := by
      intro o
      cases o with
      | none => simpa [indT, indN] using ih
      | some P =>
        rw [iterG_some, Ex_pure]
        simp [indN]
    have h3 := Ex_mono T hpt
    rw [Ex_add, Ex_mul_left] at h3
    have hk : 0 ≤ cn ^ k + k * ε := by positivity
    have h4 : Ex T indN * (cn ^ k + k * ε) ≤ cn * (cn ^ k + k * ε) :=
      mul_le_mul_of_nonneg_right hN hk
    have h5 : cn * (k * ε) ≤ k * ε := by
      have : 0 ≤ (k : ℝ) * ε := by positivity
      nlinarith
    rw [pow_succ]
    push_cast
    nlinarith
noncomputable def vtrial (D : PMF M) (V : M → PMF Bool) : PMF (Option M) :=
  D.bind fun P => (V P).map fun ok => if ok then some P else none
lemma vtrial_none (D : PMF M) (V : M → PMF Bool) (t : M)
    (hVt : Ex (V t) (fun b => if b then 1 else 0) = 1) :
    Ex (vtrial D V) indN ≤ 1 - (D t).toReal := by
  unfold vtrial
  have key : Ex D (fun P => 1 - (if P = t then 1 else 0)) = 1 - (D t).toReal := by
    rw [Ex_sub, Ex_const, Ex_ind]
  rw [Ex_bind, ← key]
  refine Ex_mono D fun P => ?_
  rw [Ex_map]
  by_cases hP : P = t
  · subst hP
    have : (fun b : Bool => indN (if b then some P else none)) =
        fun b => 1 - (if b then (1 : ℝ) else 0) := by
      funext b; cases b <;> simp [indN]
    rw [this, Ex_sub, Ex_const, hVt]; simp
  · have : Ex (V P) (fun b : Bool => indN (if b then some P else none)) ≤ Ex (V P) (fun _ => 1) :=
      Ex_mono _ fun b => by cases b <;> simp [indN]
    rw [Ex_const] at this
    simpa [hP] using this
lemma vtrial_bad (D : PMF M) (V : M → PMF Bool) (t : M) (ε : ℝ) (hε : 0 ≤ ε)
    (hV : ∀ P, P ≠ t → Ex (V P) (fun b => if b then 1 else 0) ≤ ε) :
    Ex (vtrial D V) (indB t) ≤ ε := by
  unfold vtrial
  rw [Ex_bind, ← Ex_const D ε]
  refine Ex_mono D fun P => ?_
  rw [Ex_map]
  by_cases hP : P = t
  · subst hP
    have : (fun b : Bool => indB P (if b then some P else none)) = fun _ => 0 := by
      funext b; cases b <;> simp [indB]
    rw [this, Ex_const]; exact hε
  · have : (fun b : Bool => indB t (if b then some P else none)) =
        fun b => if b then (1 : ℝ) else 0 := by
      funext b; cases b <;> simp [indB, hP]
    rw [this]; exact hV P hP
lemma vtrial_good (D : PMF M) (V : M → PMF Bool) (t : M)
    (hVt : Ex (V t) (fun b => if b then 1 else 0) = 1) :
    (D t).toReal ≤ Ex (vtrial D V) (indT t) := by
  unfold vtrial
  rw [Ex_bind]
  have h0 : ∀ P, 0 ≤ Ex (V P) (fun b : Bool => indT t (if b then some P else none)) := fun P =>
    Ex_nonneg _ fun b => indT_nonneg _ _
  have := Ex_single D (fun P => (Ex_map (V P) (fun ok => if ok then some P else none) (indT t)).symm ▸ h0 P) t
  refine le_trans ?_ this
  rw [Ex_map]
  have : (fun b : Bool => indT t (if b then some t else none)) = fun b => if b then (1 : ℝ) else 0 := by
    funext b; cases b <;> simp [indT]
  rw [this, hVt, mul_one]
end Ind
section Freiv
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
lemma freiv_succ_ex {m : ℕ} (B C Q : Matrix (Fin m) (Fin m) F) (k : ℕ) :
    Ex (freiv B C Q (k + 1)) (fun b => if b then 1 else 0) =
      Ex (PMF.uniformOfFintype (Fin m → F)) (fun w => if B *ᵥ (C *ᵥ w) = Q *ᵥ w then
        Ex (freiv B C Q k) (fun b => if b then 1 else 0) else 0) := by
  rw [freiv, Ex_bind]
  congr 1
  funext w
  rw [Ex_map]
  by_cases h : B *ᵥ (C *ᵥ w) = Q *ᵥ w
  · rw [if_pos h]; congr 1; funext b; simp [h]
  · rw [if_neg h]
    have : ∀ b : Bool, (decide (B *ᵥ (C *ᵥ w) = Q *ᵥ w) && b) = false := fun b => by
      rw [decide_eq_false h, Bool.false_and]
    simp only [this]; simp [Ex_const]
lemma freiv_self {m : ℕ} (B C : Matrix (Fin m) (Fin m) F) (k : ℕ) :
    Ex (freiv B C (B * C) k) (fun b => if b then 1 else 0) = 1 := by
  induction k with
  | zero => simp [freiv, Ex_pure]
  | succ k ih =>
    rw [freiv_succ_ex]
    simp [Matrix.mulVec_mulVec, ih, Ex_const]
lemma freiv_one_vec {m : ℕ} (B C Q : Matrix (Fin m) (Fin m) F) (hQ : Q ≠ B * C) :
    Ex (PMF.uniformOfFintype (Fin m → F)) (fun w => if B *ᵥ (C *ᵥ w) = Q *ᵥ w then 1 else 0)
      ≤ 1 / 2 := by
  rw [Ex_uniform, Finset.sum_boole]
  obtain ⟨i, j, hij⟩ : ∃ i j, (B * C) i j ≠ Q i j := by
    by_contra hc
    push Not at hc
    exact hQ (Matrix.ext fun i j => (hc i j).symm)
  set Z := Finset.univ.filter fun w : Fin m → F => B *ᵥ (C *ᵥ w) = Q *ᵥ w with hZ
  set Zc := Finset.univ.filter fun w : Fin m → F => ¬ (B *ᵥ (C *ᵥ w) = Q *ᵥ w) with hZc
  have hcard : Z.card ≤ Zc.card := by
    refine Finset.card_le_card_of_injOn (fun w => w + Pi.single j 1) ?_ ?_
    · intro w hw
      simp only [hZ, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw
      simp only [hZc, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      intro h2
      rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add, hw] at h2
      have h3 : B *ᵥ (C *ᵥ Pi.single j 1) = Q *ᵥ Pi.single j 1 := add_left_cancel h2
      rw [Matrix.mulVec_mulVec] at h3
      have h4 := congrFun h3 i
      simp [Matrix.mulVec, dotProduct, Pi.single_apply] at h4
      exact hij h4
    · intro a _ b _ hab
      simpa using hab
  have htot : Z.card + Zc.card = Fintype.card (Fin m → F) := by
    rw [hZ, hZc, Finset.card_filter_add_card_filter_not]; rfl
  have hpos : (0 : ℝ) < Fintype.card (Fin m → F) := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hpos]
  have : (Z.card : ℝ) + Zc.card = Fintype.card (Fin m → F) := by exact_mod_cast htot
  have h5 : (Z.card : ℝ) ≤ Zc.card := by exact_mod_cast hcard
  linarith
lemma freiv_ne {m : ℕ} (B C Q : Matrix (Fin m) (Fin m) F) (hQ : Q ≠ B * C) (k : ℕ) :
    Ex (freiv B C Q k) (fun b => if b then 1 else 0) ≤ (1 / 2) ^ k := by
  induction k with
  | zero => simp [freiv, Ex_pure]
  | succ k ih =>
    rw [freiv_succ_ex]
    have h0 : 0 ≤ Ex (freiv B C Q k) (fun b => if b then 1 else 0) :=
      Ex_nonneg _ fun b => by split_ifs <;> norm_num
    calc _ ≤ Ex (PMF.uniformOfFintype (Fin m → F))
          (fun w => (1 / 2 : ℝ) ^ k * (if B *ᵥ (C *ᵥ w) = Q *ᵥ w then 1 else 0)) :=
          Ex_mono _ fun w => by
            split_ifs
            · rw [mul_one]; exact ih
            · simp
      _ ≤ (1 / 2) ^ k * (1 / 2) := by
          rw [Ex_mul_left]
          exact mul_le_mul_of_nonneg_left (freiv_one_vec B C Q hQ) (by positivity)
      _ = (1 / 2) ^ (k + 1) := by ring
end Freiv
lemma pow_le_pow_add (p a f : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hf : 0 ≤ f) (hpa : p ≤ a + f) (L : ℕ) : p ^ L ≤ a ^ L + L * f := by
  induction L with
  | zero => simp
  | succ L ih =>
    have haL : a ^ L ≤ 1 := pow_le_one₀ ha0 ha1
    have haL0 : 0 ≤ a ^ L := pow_nonneg ha0 L
    have hLf : 0 ≤ (L : ℝ) * f := by positivity
    have e1 : p ^ (L + 1) = p * p ^ L := by ring
    have e2 : p * p ^ L ≤ p * (a ^ L + L * f) := mul_le_mul_of_nonneg_left ih hp0
    have e3 : p * a ^ L ≤ (a + f) * a ^ L := mul_le_mul_of_nonneg_right hpa haL0
    have e4 : p * (L * f) ≤ L * f := by nlinarith
    have e5 : f * a ^ L ≤ f := by nlinarith
    have e6 : a ^ (L + 1) = a * a ^ L := by ring
    rw [e1, e6]; push_cast
    nlinarith
lemma num_pow : (511 / 512 : ℝ) ^ 1800 ≤ 1 / 25 := by
  have h1 : (511 / 512 : ℝ) ^ 1800 = ((511 / 512 : ℝ) ^ 8) ^ 225 := by rw [← pow_mul]
  have h2 : (511 / 512 : ℝ) ^ 8 ≤ 9845 / 10000 := by norm_num
  have h3 : ((9845 / 10000 : ℝ)) ^ 225 ≤ 1 / 25 := by norm_num
  rw [h1]
  calc ((511 / 512 : ℝ) ^ 8) ^ 225 ≤ (9845 / 10000) ^ 225 := pow_le_pow_left₀ (by positivity) h2 _
    _ ≤ 1 / 25 := h3
end ZamirInversion581.Mult.ZI.FAO
end

section
set_option autoImplicit false
open ZamirInversion581.Mult Matrix
namespace ZamirInversion581.Mult.FAO22
variable {F : Type*} {n : ℕ}
def blkE (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
  finSumFinEquiv.trans (finCongr (two_mul n).symm)
lemma blkE_symm_castLE (i : Fin n) :
    (blkE n).symm (Fin.castLE (by omega) i) = Sum.inl i := by
  apply (blkE n).injective
  simp only [Equiv.apply_symm_apply]
  ext; simp [blkE]
lemma upperLeft_reindex (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) :
    upperLeft (Matrix.reindex (blkE n) (blkE n) M) = M.toBlocks₁₁ := by
  ext i j
  simp [upperLeft, Matrix.toBlocks₁₁, blkE_symm_castLE]
variable [Field F]
lemma blockMat_inv (A B C D : Matrix (Fin n) (Fin n) F) :
    (blockMat A B C D)⁻¹ = Matrix.reindex (blkE n) (blkE n) (Matrix.fromBlocks A B C D)⁻¹ := by
  show (Matrix.reindex (blkE n) (blkE n) (Matrix.fromBlocks A B C D))⁻¹ = _
  rw [Matrix.inv_reindex]
lemma schur_upperLeft (A B C R : Matrix (Fin n) (Fin n) F) (hR : IsUnit R)
    (hS : IsUnit (A - B * R * C)) :
    upperLeft (blockMat A B C R⁻¹)⁻¹ = (A - B * R * C)⁻¹ := by
  have hRd : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).1 hR
  have hSd : IsUnit (A - B * R * C).det := (Matrix.isUnit_iff_isUnit_det _).1 hS
  set S := A - B * R * C with hSdef
  have hRR : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hRd
  have hSS : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hSd
  set X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F :=
    Matrix.fromBlocks S⁻¹ (-(S⁻¹ * B * R)) (-(R * C * S⁻¹)) (R + R * C * S⁻¹ * B * R) with hX
  have hmul : Matrix.fromBlocks A B C R⁻¹ * X = 1 := by
    rw [hX, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    have e1 : A * S⁻¹ + B * -(R * C * S⁻¹) = 1 := by
      rw [← hSS, hSdef]; noncomm_ring
    have e2 : A * -(S⁻¹ * B * R) + B * (R + R * C * S⁻¹ * B * R) = 0 := by
      have : A * -(S⁻¹ * B * R) + B * (R + R * C * S⁻¹ * B * R)
          = -((A - B * R * C) * S⁻¹) * (B * R) + B * R := by noncomm_ring
      rw [this, ← hSdef, hSS]; noncomm_ring
    have e3 : C * S⁻¹ + R⁻¹ * -(R * C * S⁻¹) = 0 := by
      have : C * S⁻¹ + R⁻¹ * -(R * C * S⁻¹) = C * S⁻¹ - (R⁻¹ * R) * C * S⁻¹ := by noncomm_ring
      rw [this, hRR]; noncomm_ring
    have e4 : C * -(S⁻¹ * B * R) + R⁻¹ * (R + R * C * S⁻¹ * B * R) = 1 := by
      have : C * -(S⁻¹ * B * R) + R⁻¹ * (R + R * C * S⁻¹ * B * R)
          = R⁻¹ * R + ((R⁻¹ * R) * C * S⁻¹ * B * R - C * S⁻¹ * B * R) := by noncomm_ring
      rw [this, hRR]; noncomm_ring
    rw [e1, e2, e3, e4]
  have hinv : (Matrix.fromBlocks A B C R⁻¹)⁻¹ = X := Matrix.inv_eq_right_inv hmul
  rw [blockMat_inv, upperLeft_reindex, hinv, hX, Matrix.toBlocks_fromBlocks₁₁]
end ZamirInversion581.Mult.FAO22
theorem ZamirInversion581.Mult.ZI.FAO.ideal_identity {F : Type*} [Field F] {n : ℕ} (B C R A A' : Matrix (Fin n) (Fin n) F)
    (hE : EventE B C R A A') :
    upperLeft (idealM B C R A)⁻¹ = (schurS B C R A)⁻¹ ∧
    upperLeft (idealM' B C R A')⁻¹ = (schurS' B C R A')⁻¹ ∧
    A + A' - (upperLeft (idealM B C R A)⁻¹)⁻¹ - (upperLeft (idealM' B C R A')⁻¹)⁻¹ = B * C := by
  obtain ⟨hR, hR', hS, hS'⟩ := hE
  have h1 : upperLeft (idealM B C R A)⁻¹ = (schurS B C R A)⁻¹ :=
    ZamirInversion581.Mult.FAO22.schur_upperLeft A B C R hR hS
  have h2 : upperLeft (idealM' B C R A')⁻¹ = (schurS' B C R A')⁻¹ :=
    ZamirInversion581.Mult.FAO22.schur_upperLeft A' B C (1 - R) hR' hS'
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2, Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hS),
    Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hS')]
  simp only [schurS, schurS']
  noncomm_ring
end

section
set_option autoImplicit false
open ZamirInversion581.Mult Matrix
namespace ZamirInversion581.Mult.FAO22L
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
lemma callCorrect_nonneg (I : InversionOracle F) (m : ℕ) (Y : Matrix (Fin m) (Fin m) F) :
    0 ≤ callCorrect I m Y := ENNReal.toReal_nonneg
lemma callCorrect_le_one (I : InversionOracle F) (m : ℕ) (Y : Matrix (Fin m) (Fin m) F) :
    callCorrect I m Y ≤ 1 := by
  unfold callCorrect
  have h := (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) ENNReal.one_ne_top).2
    (PMF.coe_le_one (I m Y) Y⁻¹)
  simpa using h
noncomputable def phi (I : InversionOracle F) (m : ℕ) (Y : Matrix (Fin m) (Fin m) F) : ℝ :=
  1 - callCorrect I m Y
lemma phi_nonneg (I : InversionOracle F) (m : ℕ) (Y : Matrix (Fin m) (Fin m) F) :
    0 ≤ phi I m Y := by unfold phi; linarith [callCorrect_le_one I m Y]
open Classical in
noncomputable def gfun (I : InversionOracle F) (m : ℕ) (Y : Matrix (Fin m) (Fin m) F) : ℝ :=
  if IsUnit Y then phi I m Y else 0
open Classical in
noncomputable def hfun (I : InversionOracle F) (m : ℕ) (Y : Matrix (Fin m) (Fin m) F) : ℝ :=
  if IsUnit Y then phi I m Y⁻¹ else 0
lemma gfun_nonneg (I : InversionOracle F) (m : ℕ) (Y : Matrix (Fin m) (Fin m) F) :
    0 ≤ gfun I m Y := by unfold gfun; split_ifs <;> simp [phi_nonneg]
lemma hfun_nonneg (I : InversionOracle F) (m : ℕ) (Y : Matrix (Fin m) (Fin m) F) :
    0 ≤ hfun I m Y := by unfold hfun; split_ifs <;> simp [phi_nonneg]
open Classical in
lemma sum_isUnit (m : ℕ) (f : Matrix (Fin m) (Fin m) F → ℝ) :
    (∑ Y, if IsUnit Y then f Y else 0) =
      ∑ g : Matrix.GeneralLinearGroup (Fin m) F, f (g : Matrix (Fin m) (Fin m) F) := by
  rw [← Finset.sum_filter]
  have : (Finset.univ.filter fun Y : Matrix (Fin m) (Fin m) F => IsUnit Y) =
      (Finset.univ : Finset (Matrix.GeneralLinearGroup (Fin m) F)).map
        ⟨Units.val, Units.val_injective⟩ := by
    ext Y
    rw [Finset.mem_filter, Finset.mem_map]
    constructor
    · rintro ⟨-, u, rfl⟩; exact ⟨u, Finset.mem_univ _, rfl⟩
    · rintro ⟨u, -, rfl⟩; exact ⟨Finset.mem_univ _, u.isUnit⟩
  rw [this, Finset.sum_map]
  rfl
lemma sum_gfun_le (I : InversionOracle F) (m : ℕ)
    (h : 1 - (1 : ℝ) / 10 ^ 6 ≤ inverterSuccess I m) :
    (∑ Y, gfun I m Y) ≤ (Fintype.card (Matrix (Fin m) (Fin m) F) : ℝ) * (1 / 10 ^ 6) := by
  classical
  have e1 : (∑ Y, gfun I m Y) =
      ∑ g : Matrix.GeneralLinearGroup (Fin m) F, (1 - (I m (g : Matrix (Fin m) (Fin m) F)
        ((g⁻¹ : Matrix.GeneralLinearGroup (Fin m) F) : Matrix (Fin m) (Fin m) F)).toReal) := by
    unfold gfun
    rw [show (∑ Y, (if IsUnit Y then phi I m Y else 0)) = _ from sum_isUnit m (phi I m)]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp [phi, callCorrect, Matrix.coe_units_inv]
  have hcard : (0 : ℝ) < Fintype.card (Matrix.GeneralLinearGroup (Fin m) F) := by
    exact_mod_cast Fintype.card_pos
  have hsucc : inverterSuccess I m = (∑ g : Matrix.GeneralLinearGroup (Fin m) F,
      (I m (g : Matrix (Fin m) (Fin m) F)
        ((g⁻¹ : Matrix.GeneralLinearGroup (Fin m) F) : Matrix (Fin m) (Fin m) F)).toReal) /
      (Fintype.card (Matrix.GeneralLinearGroup (Fin m) F) : ℝ) := rfl
  rw [e1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [hsucc, le_div_iff₀ hcard] at h
  have hle : (Fintype.card (Matrix.GeneralLinearGroup (Fin m) F) : ℝ) ≤
      Fintype.card (Matrix (Fin m) (Fin m) F) := by
    exact_mod_cast Fintype.card_le_of_injective _ Units.val_injective
  nlinarith
lemma sum_hfun_eq (I : InversionOracle F) (m : ℕ) :
    (∑ Y, hfun I m Y) = ∑ Y, gfun I m Y := by
  classical
  unfold hfun gfun
  rw [show (∑ Y, (if IsUnit Y then phi I m Y⁻¹ else 0)) = _ from
    sum_isUnit m (fun Y => phi I m Y⁻¹),
    show (∑ Y, (if IsUnit Y then phi I m Y else 0)) = _ from sum_isUnit m (phi I m)]
  rw [← Equiv.sum_comp (Equiv.inv (Matrix.GeneralLinearGroup (Fin m) F))]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp [Matrix.coe_units_inv]
lemma two_bound (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    1 - x * y ≤ (1 - x) + (1 - y) := by
  nlinarith [mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 hy1)]
lemma six_bound (a b c d e f : ℝ) (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) (hc : 0 ≤ c ∧ c ≤ 1)
    (hd : 0 ≤ d ∧ d ≤ 1) (he : 0 ≤ e ∧ e ≤ 1) (hf : 0 ≤ f ∧ f ≤ 1) :
    1 - a * b * c * d * e * f ≤ (1 - a) + (1 - b) + (1 - c) + (1 - d) + (1 - e) + (1 - f) := by
  have p2 : 0 ≤ a * b ∧ a * b ≤ 1 := ⟨mul_nonneg ha.1 hb.1, mul_le_one₀ ha.2 hb.1 hb.2⟩
  have p3 : 0 ≤ a * b * c ∧ a * b * c ≤ 1 := ⟨mul_nonneg p2.1 hc.1, mul_le_one₀ p2.2 hc.1 hc.2⟩
  have p4 : 0 ≤ a * b * c * d ∧ a * b * c * d ≤ 1 :=
    ⟨mul_nonneg p3.1 hd.1, mul_le_one₀ p3.2 hd.1 hd.2⟩
  have p5 : 0 ≤ a * b * c * d * e ∧ a * b * c * d * e ≤ 1 :=
    ⟨mul_nonneg p4.1 he.1, mul_le_one₀ p4.2 he.1 he.2⟩
  have := two_bound _ _ p5.1 p5.2 hf.1 hf.2
  have := two_bound _ _ p4.1 p4.2 he.1 he.2
  have := two_bound _ _ p3.1 p3.2 hd.1 hd.2
  have := two_bound _ _ p2.1 p2.2 hc.1 hc.2
  have := two_bound _ _ ha.1 ha.2 hb.1 hb.2
  linarith
lemma isUnit_blockMat_inv {n : ℕ} (A B C R : Matrix (Fin n) (Fin n) F) (hR : IsUnit R)
    (hS : IsUnit (A - B * R * C)) : IsUnit (blockMat A B C R⁻¹) := by
  have hRd : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).1 hR
  have hSd : IsUnit (A - B * R * C).det := (Matrix.isUnit_iff_isUnit_det _).1 hS
  rw [Matrix.isUnit_iff_isUnit_det]
  show IsUnit (Matrix.reindex _ _ (Matrix.fromBlocks A B C R⁻¹)).det
  rw [Matrix.det_reindex_self]
  letI : Invertible R⁻¹ := Matrix.invertibleOfIsUnitDet _ (Matrix.isUnit_nonsing_inv_det R hRd)
  rw [Matrix.det_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv, Matrix.nonsing_inv_nonsing_inv R hRd]
  exact (Matrix.isUnit_nonsing_inv_det R hRd).mul hSd
variable {n : ℕ}
abbrev Mt (F : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) F
open Classical in
noncomputable def tsum6 (I : InversionOracle F) (B C R A A' : Mt F n) : ℝ :=
  gfun I n R + gfun I n (1 - R) +
  (if IsUnit R then gfun I (2 * n) (blockMat A B C R⁻¹) else 0) +
  (if IsUnit (1 - R) then gfun I (2 * n) (blockMat A' B C (1 - R)⁻¹) else 0) +
  hfun I n (A - B * R * C) + hfun I n (A' - B * (1 - R) * C)
lemma pointwise (I : InversionOracle F) (B C R A A' : Mt F n) :
    idealFailureOnE I B C R A A' ≤ tsum6 I B C R A A' := by
  classical
  unfold idealFailureOnE tsum6
  have n1 := gfun_nonneg I n R
  have n2 := gfun_nonneg I n (1 - R)
  have n3 : 0 ≤ (if IsUnit R then gfun I (2 * n) (blockMat A B C R⁻¹) else 0) := by
    split_ifs <;> simp [gfun_nonneg]
  have n4 : 0 ≤ (if IsUnit (1 - R) then gfun I (2 * n) (blockMat A' B C (1 - R)⁻¹) else 0) := by
    split_ifs <;> simp [gfun_nonneg]
  have n5 := hfun_nonneg I n (A - B * R * C)
  have n6 := hfun_nonneg I n (A' - B * (1 - R) * C)
  by_cases hE : EventE B C R A A'
  · rw [if_pos hE]
    obtain ⟨hR, hR', hS, hS'⟩ := hE
    have hM := isUnit_blockMat_inv A B C R hR hS
    have hM' := isUnit_blockMat_inv A' B C (1 - R) hR' hS'
    simp only [schurS, schurS'] at hS hS' ⊢
    simp only [hR, hR', if_true, gfun, hfun, hM, hM', hS, hS', idealM, idealM', phi]
    exact six_bound _ _ _ _ _ _ ⟨callCorrect_nonneg _ _ _, callCorrect_le_one _ _ _⟩
      ⟨callCorrect_nonneg _ _ _, callCorrect_le_one _ _ _⟩
      ⟨callCorrect_nonneg _ _ _, callCorrect_le_one _ _ _⟩
      ⟨callCorrect_nonneg _ _ _, callCorrect_le_one _ _ _⟩
      ⟨callCorrect_nonneg _ _ _, callCorrect_le_one _ _ _⟩
      ⟨callCorrect_nonneg _ _ _, callCorrect_le_one _ _ _⟩
  · rw [if_neg hE]; linarith
lemma sum_le_of_injOn {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y] (p : X → Prop)
    [DecidablePred p] (g : X → Y) (f : Y → ℝ) (hf : ∀ y, 0 ≤ f y)
    (hg : ∀ x y, p x → p y → g x = g y → x = y) :
    (∑ x, if p x then f (g x) else 0) ≤ ∑ y, f y := by
  rw [← Finset.sum_filter, ← Finset.sum_image (f := f) (g := g) (fun a ha b hb hab =>
    hg a b (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2 hab)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => hf _)
lemma sum_shift (c : Mt F n) (f : Mt F n → ℝ) : (∑ A, f (A - c)) = ∑ A, f A :=
  Equiv.sum_comp (Equiv.subRight c) f
lemma sum_oneSub (f : Mt F n → ℝ) : (∑ R, f (1 - R)) = ∑ R, f R :=
  Equiv.sum_comp (Equiv.subLeft 1) f
lemma blockMat_inj (A B C D A' B' C' D' : Mt F n) (h : blockMat A B C D = blockMat A' B' C' D') :
    A = A' ∧ B = B' ∧ C = C' ∧ D = D' := by
  have h2 : Matrix.fromBlocks A B C D = Matrix.fromBlocks A' B' C' D' :=
    (Matrix.reindex _ _).injective h
  rw [Matrix.fromBlocks_inj] at h2
  exact h2
lemma card_two (n : ℕ) : Fintype.card (Mt F (2 * n)) = Fintype.card (Mt F n) ^ 4 := by
  have h : ∀ m : ℕ, Fintype.card (Mt F m) = Fintype.card F ^ (m * m) := by
    intro m
    rw [Fintype.card_eq_nat_card]
    show Nat.card (Fin m → Fin m → F) = _
    rw [Nat.card_fun, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_fin, ← pow_mul]
  rw [h, h, ← pow_mul]
  ring_nf
theorem main (hn : 3 ≤ n) (I : InversionOracle F)
    (h₁ : 1 - (1 : ℝ) / 10 ^ 6 ≤ inverterSuccess I n)
    (h₂ : 1 - (1 : ℝ) / 10 ^ 6 ≤ inverterSuccess I (2 * n)) :
    unifMean (fun ω : Mt F n × Mt F n × Mt F n × Mt F n × Mt F n =>
      idealFailureOnE I ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 ω.2.2.2.2) ≤ 6 / 10 ^ 6 := by
  classical
  set N : ℝ := (Fintype.card (Mt F n) : ℝ) with hN
  have hNpos : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have G1 : (∑ Y, gfun I n Y) ≤ N * (1 / 10 ^ 6) := sum_gfun_le I n h₁
  have G2 : (∑ Y, gfun I (2 * n) Y) ≤ N ^ 4 * (1 / 10 ^ 6) := by
    have := sum_gfun_le I (2 * n) h₂
    rw [show (Fintype.card (Matrix (Fin (2 * n)) (Fin (2 * n)) F) : ℝ) = N ^ 4 by
      rw [hN]; exact_mod_cast card_two (F := F) n] at this
    exact this
  have H1 : (∑ Y, hfun I n Y) ≤ N * (1 / 10 ^ 6) := by rw [sum_hfun_eq]; exact G1
  have S1 : (∑ ω : Mt F n × Mt F n × Mt F n × Mt F n × Mt F n, gfun I n ω.2.2.1) =
      N ^ 4 * ∑ R, gfun I n R := by
    simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Nat.cast_mul, ← hN, nsmul_eq_mul,
      ← Finset.mul_sum] <;> ring
  have S2 : (∑ ω : Mt F n × Mt F n × Mt F n × Mt F n × Mt F n, gfun I n (1 - ω.2.2.1)) =
      N ^ 4 * ∑ R, gfun I n R := by
    simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Nat.cast_mul, ← hN, nsmul_eq_mul,
      ← Finset.mul_sum, sum_oneSub] <;> ring
  have S5 : (∑ ω : Mt F n × Mt F n × Mt F n × Mt F n × Mt F n,
      hfun I n (ω.2.2.2.1 - ω.1 * ω.2.2.1 * ω.2.1)) = N ^ 4 * ∑ A, hfun I n A := by
    simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Nat.cast_mul, ← hN, nsmul_eq_mul,
      ← Finset.mul_sum, sum_shift] <;> ring
  have S6 : (∑ ω : Mt F n × Mt F n × Mt F n × Mt F n × Mt F n,
      hfun I n (ω.2.2.2.2 - ω.1 * (1 - ω.2.2.1) * ω.2.1)) = N ^ 4 * ∑ A, hfun I n A := by
    simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Nat.cast_mul, ← hN, nsmul_eq_mul,
      ← Finset.mul_sum, sum_shift] <;> ring
  have S3 : (∑ ω : Mt F n × Mt F n × Mt F n × Mt F n × Mt F n,
      (if IsUnit ω.2.2.1 then gfun I (2 * n) (blockMat ω.2.2.2.1 ω.1 ω.2.1 ω.2.2.1⁻¹) else 0)) ≤
      N * ∑ Y, gfun I (2 * n) Y := by
    have e : (∑ ω : Mt F n × Mt F n × Mt F n × Mt F n × Mt F n,
        (if IsUnit ω.2.2.1 then gfun I (2 * n) (blockMat ω.2.2.2.1 ω.1 ω.2.1 ω.2.2.1⁻¹) else 0)) =
        N * ∑ x : Mt F n × Mt F n × Mt F n × Mt F n,
          (if IsUnit x.2.2.1 then gfun I (2 * n) (blockMat x.2.2.2 x.1 x.2.1 x.2.2.1⁻¹) else 0) := by
      simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Nat.cast_mul, ← hN, nsmul_eq_mul,
        ← Finset.mul_sum] <;> ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ hNpos.le
    refine sum_le_of_injOn (fun x : Mt F n × Mt F n × Mt F n × Mt F n => IsUnit x.2.2.1)
      (fun x => blockMat x.2.2.2 x.1 x.2.1 x.2.2.1⁻¹) _ (gfun_nonneg I _) ?_
    rintro ⟨B, C, R, A⟩ ⟨B', C', R', A'⟩ hR hR' h
    obtain ⟨h1, h2, h3, h4⟩ := blockMat_inj _ _ _ _ _ _ _ _ h
    have : R = R' := by
      rw [← Matrix.nonsing_inv_nonsing_inv R ((Matrix.isUnit_iff_isUnit_det R).1 hR), h4,
        Matrix.nonsing_inv_nonsing_inv R' ((Matrix.isUnit_iff_isUnit_det R').1 hR')]
    simp_all
  have S4 : (∑ ω : Mt F n × Mt F n × Mt F n × Mt F n × Mt F n,
      (if IsUnit (1 - ω.2.2.1) then
        gfun I (2 * n) (blockMat ω.2.2.2.2 ω.1 ω.2.1 (1 - ω.2.2.1)⁻¹) else 0)) ≤
      N * ∑ Y, gfun I (2 * n) Y := by
    have e : (∑ ω : Mt F n × Mt F n × Mt F n × Mt F n × Mt F n,
        (if IsUnit (1 - ω.2.2.1) then
          gfun I (2 * n) (blockMat ω.2.2.2.2 ω.1 ω.2.1 (1 - ω.2.2.1)⁻¹) else 0)) =
        N * ∑ x : Mt F n × Mt F n × Mt F n × Mt F n,
          (if IsUnit (1 - x.2.2.1) then
            gfun I (2 * n) (blockMat x.2.2.2 x.1 x.2.1 (1 - x.2.2.1)⁻¹) else 0) := by
      simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Nat.cast_mul, ← hN, nsmul_eq_mul,
        ← Finset.mul_sum] <;> ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ hNpos.le
    refine sum_le_of_injOn (fun x : Mt F n × Mt F n × Mt F n × Mt F n => IsUnit (1 - x.2.2.1))
      (fun x => blockMat x.2.2.2 x.1 x.2.1 (1 - x.2.2.1)⁻¹) _ (gfun_nonneg I _) ?_
    rintro ⟨B, C, R, A⟩ ⟨B', C', R', A'⟩ hR hR' h
    obtain ⟨h1, h2, h3, h4⟩ := blockMat_inj _ _ _ _ _ _ _ _ h
    have h5 : 1 - R = 1 - R' := by
      rw [← Matrix.nonsing_inv_nonsing_inv (1 - R) ((Matrix.isUnit_iff_isUnit_det _).1 hR), h4,
        Matrix.nonsing_inv_nonsing_inv (1 - R') ((Matrix.isUnit_iff_isUnit_det _).1 hR')]
    have : R = R' := sub_right_injective h5
    simp_all
  have hsum : (∑ ω : Mt F n × Mt F n × Mt F n × Mt F n × Mt F n,
      idealFailureOnE I ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 ω.2.2.2.2) ≤
      6 / 10 ^ 6 * N ^ 5 := by
    calc _ ≤ ∑ ω : Mt F n × Mt F n × Mt F n × Mt F n × Mt F n,
          tsum6 I ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 ω.2.2.2.2 :=
          Finset.sum_le_sum fun ω _ => pointwise I _ _ _ _ _
      _ = (∑ ω : Mt F n × Mt F n × Mt F n × Mt F n × Mt F n, gfun I n ω.2.2.1) +
          (∑ ω : Mt F n × Mt F n × Mt F n × Mt F n × Mt F n, gfun I n (1 - ω.2.2.1)) +
          (∑ ω : Mt F n × Mt F n × Mt F n × Mt F n × Mt F n,
            (if IsUnit ω.2.2.1 then gfun I (2 * n) (blockMat ω.2.2.2.1 ω.1 ω.2.1 ω.2.2.1⁻¹)
              else 0)) +
          (∑ ω : Mt F n × Mt F n × Mt F n × Mt F n × Mt F n,
            (if IsUnit (1 - ω.2.2.1) then
              gfun I (2 * n) (blockMat ω.2.2.2.2 ω.1 ω.2.1 (1 - ω.2.2.1)⁻¹) else 0)) +
          (∑ ω : Mt F n × Mt F n × Mt F n × Mt F n × Mt F n,
            hfun I n (ω.2.2.2.1 - ω.1 * ω.2.2.1 * ω.2.1)) +
          (∑ ω : Mt F n × Mt F n × Mt F n × Mt F n × Mt F n,
            hfun I n (ω.2.2.2.2 - ω.1 * (1 - ω.2.2.1) * ω.2.1)) := by
          simp only [tsum6, Finset.sum_add_distrib]
      _ ≤ _ := by
          rw [S1, S2, S5, S6]
          have hN4 : 0 ≤ N ^ 4 := by positivity
          nlinarith [mul_le_mul_of_nonneg_left G1 hN4, mul_le_mul_of_nonneg_left H1 hN4,
            mul_le_mul_of_nonneg_left G2 hNpos.le]
  unfold unifMean
  have hc : (Fintype.card (Mt F n × Mt F n × Mt F n × Mt F n × Mt F n) : ℝ) = N ^ 5 := by
    simp only [Fintype.card_prod, Nat.cast_mul, hN]; ring
  rw [hc, div_le_iff₀ (by positivity)]
  exact hsum
end ZamirInversion581.Mult.FAO22L
theorem ZamirInversion581.Mult.ZI.FAO.lemma_2_2 (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) (hn : 3 ≤ n)
    (I : InversionOracle F)
    (h₁ : 1 - (1 : ℝ) / 10 ^ 6 ≤ inverterSuccess I n)
    (h₂ : 1 - (1 : ℝ) / 10 ^ 6 ≤ inverterSuccess I (2 * n)) :
    unifMean (fun ω : Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F ×
        Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F =>
      idealFailureOnE I ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 ω.2.2.2.2) ≤ 6 / 10 ^ 6 :=
  ZamirInversion581.Mult.FAO22L.main hn I h₁ h₂
end


