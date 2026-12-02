-- Prove2me | solution 1 for GPhNGIDiffusion.OccupationCLT.dg_cqlf
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T09:00:47.104579+00:00
-- url     : https://prove2.me/submissions/68f2e9cc-f63f-4fa4-9b8a-db83d4a5b40b

import Mathlib
import Definitions.hex_9a.hex_ff.Def_GPhNGIDiffusion_OccupationCLT_Model


open Matrix

namespace GPhNGIDiffusion.OccupationCLT.CQ

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ}

/-- A nonempty set of phases that `P` never leaves, on which `P` is stochastic, makes `1 − P`
singular. -/
lemma closed_class_singular (P : Matrix (Fin d) (Fin d) ℝ) (T : Finset (Fin d))
    (hT : T.Nonempty) (hrow : ∀ i ∈ T, ∑ j ∈ T, P i j = 1)
    (hout : ∀ i ∈ T, ∀ j ∉ T, P i j = 0) : ¬ IsUnit (1 - P) := by
  intro hU
  set A : Matrix T T ℝ := (1 - P).submatrix Subtype.val Subtype.val with hA
  have h1 : A *ᵥ (fun _ => (1 : ℝ)) = 0 := by
    funext i
    show ∑ j : T, (1 - P) (i : Fin d) (j : Fin d) * 1 = 0
    simp only [mul_one]
    rw [Finset.sum_coe_sort T (fun j => (1 - P) (i : Fin d) j)]
    simp only [Matrix.sub_apply, Finset.sum_sub_distrib, one_apply]
    rw [Finset.sum_ite_eq, if_pos i.2, hrow i i.2, sub_self]
  have hdet : A.det = 0 := by
    rw [← exists_mulVec_eq_zero_iff]
    refine ⟨fun _ => 1, ?_, h1⟩
    obtain ⟨t, ht⟩ := hT
    intro h; have := congrFun h ⟨t, ht⟩; simp at this
  obtain ⟨z, hz, hzA⟩ := exists_vecMul_eq_zero_iff.2 hdet
  set zt : Fin d → ℝ := fun i => if h : i ∈ T then z ⟨i, h⟩ else 0 with hzt
  have hzt0 : zt ᵥ* (1 - P) = 0 := by
    funext j
    simp only [vecMul, dotProduct, Pi.zero_apply]
    have e : ∑ i, zt i * (1 - P) i j = ∑ i : T, z i * (1 - P) i j := by
      calc ∑ i, zt i * (1 - P) i j = ∑ i ∈ T, zt i * (1 - P) i j :=
            (Finset.sum_subset (Finset.subset_univ T) (fun i _ hi => by simp [hzt, hi])).symm
        _ = ∑ i : T, zt i * (1 - P) i j := (Finset.sum_coe_sort T _).symm
        _ = ∑ i : T, z i * (1 - P) i j := Finset.sum_congr rfl fun i _ => by simp [hzt, i.2]
    rw [e]
    by_cases hj : j ∈ T
    · have := congrFun hzA ⟨j, hj⟩
      simpa [vecMul, dotProduct, hA] using this
    · refine Finset.sum_eq_zero fun i _ => ?_
      have hij : (i : Fin d) ≠ j := fun h => hj (h ▸ i.2)
      simp [Matrix.sub_apply, one_apply, hij, hout i i.2 j hj]
  have hinj := (vecMul_injective_iff_isUnit).2 hU
  have : zt = 0 := hinj (by show zt ᵥ* (1 - P) = 0 ᵥ* (1 - P); rw [hzt0, zero_vecMul])
  apply hz
  funext i
  have := congrFun this i
  simpa [hzt, i.2] using this

/-- Monotonicity of the M-matrix `1 − P`: `(1 − P) z ≥ 0` implies `z ≥ 0`. -/
lemma mono_IP (M : Model d) (z : Fin d → ℝ) (hz : ∀ i, 0 ≤ ((1 - M.P) *ᵥ z) i) :
    ∀ i, 0 ≤ z i := by
  by_contra hneg
  push Not at hneg
  obtain ⟨i0, hi0⟩ := hneg
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨i0, Finset.mem_univ _⟩
  set m := Finset.univ.inf' hne z with hm
  have hmle : ∀ j, m ≤ z j := fun j => Finset.inf'_le _ (Finset.mem_univ j)
  have hmneg : m < 0 := lt_of_le_of_lt (hmle i0) hi0
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_inf' hne z
  set T := Finset.univ.filter (fun j => z j = m) with hT
  have hzk : z k = m := by rw [hm, hk]
  have hkT : k ∈ T := by simp [hT, hzk]
  have key : ∀ i ∈ T, (∑ j, M.P i j = 1) ∧ ∀ j, M.P i j * (z j - m) = 0 := by
    intro i hi
    have hzi : z i = m := by simpa [hT] using hi
    have h1 := hz i
    have e1 : ((1 - M.P) *ᵥ z) i = z i - ∑ j, M.P i j * z j := by
      rw [sub_mulVec, one_mulVec, Pi.sub_apply]; rfl
    rw [e1, hzi] at h1
    have h2 : ∑ j, M.P i j * (z j - m) = ∑ j, M.P i j * z j - m * ∑ j, M.P i j := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun j _ => by ring
    have h3 : 0 ≤ ∑ j, M.P i j * (z j - m) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (M.P_nonneg i j) (by linarith [hmle j])
    have hs := M.P_rowSum i
    have hs0 : 0 ≤ ∑ j, M.P i j := Finset.sum_nonneg fun j _ => M.P_nonneg i j
    have h4 : m * ∑ j, M.P i j ≥ m := by nlinarith
    have h5 : ∑ j, M.P i j * (z j - m) = 0 := by linarith
    have h6 : 1 ≤ ∑ j, M.P i j := by
      by_contra hc; push Not at hc
      have : 0 < m * (∑ j, M.P i j - 1) := mul_pos_of_neg_of_neg hmneg (by linarith)
      linarith
    refine ⟨le_antisymm hs h6, fun j => ?_⟩
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_nonneg (M.P_nonneg i j) (by linarith [hmle j])).1 h5 j (Finset.mem_univ j)
  refine closed_class_singular M.P T ⟨k, hkT⟩ (fun i hi => ?_) (fun i hi j hj => ?_) M.P_inv
  · rw [← (key i hi).1]
    refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_)
    have := (key i hi).2 j
    have hzj : z j - m ≠ 0 := by
      intro h; apply hj; simp [hT]; linarith
    exact (mul_eq_zero.1 this).resolve_right hzj
  · have := (key i hi).2 j
    have hzj : z j - m ≠ 0 := by
      intro h; apply hj; simp [hT]; linarith
    exact (mul_eq_zero.1 this).resolve_right hzj

lemma IP_isUnit (M : Model d) : IsUnit (1 - M.P) := M.P_inv

/-- Entries of `(1 − P)⁻¹` are nonnegative. -/
lemma IP_inv_nonneg (M : Model d) (i k : Fin d) : 0 ≤ (1 - M.P)⁻¹ i k := by
  have hU := (isUnit_iff_isUnit_det _).1 M.P_inv
  have h := mono_IP M ((1 - M.P)⁻¹ *ᵥ Pi.single k 1) (fun j => by
    rw [mulVec_mulVec, mul_nonsing_inv _ hU, one_mulVec]
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj])
  have e : ((1 - M.P)⁻¹ *ᵥ Pi.single k (1 : ℝ)) i = (1 - M.P)⁻¹ i k := by
    simp [mulVec, dotProduct, Pi.single_apply]
  rw [← e]; exact h i

lemma R_eq (M : Model d) : M.R = (1 - M.P)ᵀ * diagonal M.v := by
  unfold Model.R; rw [transpose_sub, transpose_one]

lemma R_apply (M : Model d) (i j : Fin d) : M.R i j = ((1 : Matrix (Fin d) (Fin d) ℝ) i j - M.P j i) * M.v j := by
  unfold Model.R
  simp [mul_diagonal, Matrix.sub_apply]

lemma R_det_ne (M : Model d) : IsUnit M.R.det := by
  rw [R_eq, det_mul, det_transpose, det_diagonal]
  refine IsUnit.mul ((isUnit_iff_isUnit_det _).1 M.P_inv) ?_
  exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.2 fun i _ => (M.v_pos i).ne')

/-- `R⁻¹ ≥ 0` entrywise. -/
lemma R_inv_apply_nonneg (M : Model d) (i k : Fin d) : 0 ≤ M.R⁻¹ i k := by
  have hU := (isUnit_iff_isUnit_det _).1 M.P_inv
  have hD : IsUnit (diagonal M.v).det := by
    rw [det_diagonal]; exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.2 fun i _ => (M.v_pos i).ne')
  have hT : IsUnit ((1 - M.P)ᵀ).det := by rw [det_transpose]; exact hU
  rw [R_eq, Matrix.mul_inv_rev, inv_diagonal, ← transpose_nonsing_inv]
  simp only [diagonal_mul, transpose_apply]
  have hv : (Ring.inverse M.v) i = (M.v i)⁻¹ := by
    have hu : IsUnit M.v := (Pi.isUnit_iff).2 fun j => IsUnit.mk0 _ (M.v_pos j).ne'
    simp [Ring.inverse, hu]
  rw [hv]
  exact mul_nonneg (inv_nonneg.2 (M.v_pos i).le) (IP_inv_nonneg M k i)

lemma R_inv_mulVec_nonneg (M : Model d) (y : Fin d → ℝ) (hy : ∀ i, 0 ≤ y i) (i : Fin d) :
    0 ≤ (M.R⁻¹ *ᵥ y) i := by
  simp only [mulVec, dotProduct]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (R_inv_apply_nonneg M i k) (hy k)

lemma R_offdiag_nonpos (M : Model d) (i j : Fin d) (h : i ≠ j) : M.R i j ≤ 0 := by
  rw [R_apply, one_apply_ne h]
  have := M.P_nonneg j i; have := M.v_pos j
  nlinarith

lemma R_diag (M : Model d) (i : Fin d) : M.R i i = M.v i := by
  rw [R_apply, one_apply_eq, M.P_diag]; ring

/-- `b = R'e ≥ 0` (the paper's assumption `e'R ≥ 0`). -/
lemma colsum_nonneg (M : Model d) (i : Fin d) : 0 ≤ ∑ k, M.R k i := by
  have e : ∑ k, M.R k i = M.v i * (1 - ∑ k, M.P i k) := by
    simp only [R_apply, sub_mul, Finset.sum_sub_distrib, one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_sub, mul_one, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun k _ => by ring
  rw [e]
  exact mul_nonneg (M.v_pos i).le (by linarith [M.P_rowSum i])

end GPhNGIDiffusion.OccupationCLT.CQ


open Matrix

namespace GPhNGIDiffusion.OccupationCLT.CQ

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ}

/-- Dirichlet-form identity: `x'A diag(ξ) x = ½∑ᵢ xᵢ²((Aξ)ᵢ + ξᵢ(e'A)ᵢ) + ½∑ᵢⱼ (−Aᵢⱼ)ξⱼ(xᵢ−xⱼ)²`. -/
lemma dirichlet (A : Matrix (Fin d) (Fin d) ℝ) (ξ x : Fin d → ℝ) :
    x ⬝ᵥ (A *ᵥ (ξ * x)) = (1 / 2) * ∑ i, x i ^ 2 * ((A *ᵥ ξ) i + ξ i * ∑ k, A k i) +
      (1 / 2) * ∑ i, ∑ j, (-A i j) * ξ j * (x i - x j) ^ 2 := by
  have hL : x ⬝ᵥ (A *ᵥ (ξ * x)) = ∑ i, ∑ j, A i j * ξ j * (x i * x j) := by
    simp only [dotProduct, mulVec, Pi.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h1 : ∑ i, x i ^ 2 * ((A *ᵥ ξ) i + ξ i * ∑ k, A k i) =
      ∑ i, ∑ j, A i j * ξ j * x i ^ 2 + ∑ i, ∑ j, A i j * ξ j * x j ^ 2 := by
    simp only [mulVec, dotProduct, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ i, ∑ j, (-A i j) * ξ j * (x i - x j) ^ 2 =
      -(∑ i, ∑ j, A i j * ξ j * x i ^ 2) + 2 * (∑ i, ∑ j, A i j * ξ j * (x i * x j)) -
        ∑ i, ∑ j, A i j * ξ j * x j ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hL, h1, h2]; ring

lemma pair_nonneg (A : Matrix (Fin d) (Fin d) ℝ) (ξ x : Fin d → ℝ)
    (hA : ∀ i j, i ≠ j → A i j ≤ 0) (hξ : ∀ j, 0 ≤ ξ j) (i j : Fin d) :
    0 ≤ (-A i j) * ξ j * (x i - x j) ^ 2 := by
  by_cases h : i = j
  · subst h; simp
  · exact mul_nonneg (mul_nonneg (by linarith [hA i j h]) (hξ j)) (sq_nonneg _)

/-- Lower bound by the diagonal part. -/
lemma dirichlet_ge (A : Matrix (Fin d) (Fin d) ℝ) (ξ x : Fin d → ℝ)
    (hA : ∀ i j, i ≠ j → A i j ≤ 0) (hξ : ∀ j, 0 ≤ ξ j) :
    (1 / 2) * ∑ i, x i ^ 2 * ((A *ᵥ ξ) i + ξ i * ∑ k, A k i) ≤ x ⬝ᵥ (A *ᵥ (ξ * x)) := by
  rw [dirichlet]
  have : 0 ≤ ∑ i, ∑ j, (-A i j) * ξ j * (x i - x j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => pair_nonneg A ξ x hA hξ i j
  linarith

/-- If the Dirichlet form vanishes (with nonnegative diagonal coefficients), then
`A(ξ∘x) = x∘(Aξ)` and `xᵢ²cᵢ = 0`. -/
lemma dirichlet_kernel (A : Matrix (Fin d) (Fin d) ℝ) (ξ x : Fin d → ℝ)
    (hA : ∀ i j, i ≠ j → A i j ≤ 0) (hξ : ∀ j, 0 ≤ ξ j)
    (hc : ∀ i, 0 ≤ (A *ᵥ ξ) i + ξ i * ∑ k, A k i) (h0 : x ⬝ᵥ (A *ᵥ (ξ * x)) = 0) :
    (∀ i, x i ^ 2 * ((A *ᵥ ξ) i + ξ i * ∑ k, A k i) = 0) ∧
      ∀ i, (A *ᵥ (ξ * x)) i = x i * (A *ᵥ ξ) i := by
  rw [dirichlet] at h0
  have hs1 : 0 ≤ ∑ i, x i ^ 2 * ((A *ᵥ ξ) i + ξ i * ∑ k, A k i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hc i)
  have hs2 : 0 ≤ ∑ i, ∑ j, (-A i j) * ξ j * (x i - x j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => pair_nonneg A ξ x hA hξ i j
  have e1 : ∑ i, x i ^ 2 * ((A *ᵥ ξ) i + ξ i * ∑ k, A k i) = 0 := by linarith
  have e2 : ∑ i, ∑ j, (-A i j) * ξ j * (x i - x j) ^ 2 = 0 := by linarith
  refine ⟨fun i => (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    mul_nonneg (sq_nonneg _) (hc i)).1 e1 i (Finset.mem_univ _), fun i => ?_⟩
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    pair_nonneg A ξ x hA hξ i j).1 e2 i (Finset.mem_univ _)
  have hij : ∀ j, (-A i j) * ξ j * (x i - x j) ^ 2 = 0 :=
    fun j => (Finset.sum_eq_zero_iff_of_nonneg fun j _ => pair_nonneg A ξ x hA hξ i j).1 hi j
      (Finset.mem_univ _)
  simp only [mulVec, dotProduct, Pi.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := hij j
  have h' : A i j * ξ j * (x j - x i) = 0 := by
    rcases mul_eq_zero.1 this with h | h
    · have : A i j * ξ j = 0 := by linarith [h]
      rw [this, zero_mul]
    · have : x i - x j = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
      have : x j - x i = 0 := by linarith
      rw [this, mul_zero]
  linear_combination h'

/-! ### The vectors `u = R⁻¹p`, `w = R⁻¹e` and the matrix `N = (I − pe')R` -/

noncomputable def uu (M : Model d) : Fin d → ℝ := M.R⁻¹ *ᵥ M.p
noncomputable def ww (M : Model d) : Fin d → ℝ := M.R⁻¹ *ᵥ (fun _ => 1)
noncomputable def NN (M : Model d) : Matrix (Fin d) (Fin d) ℝ :=
  (1 - vecMulVec M.p (fun _ => (1 : ℝ))) * M.R
noncomputable def bb (M : Model d) (i : Fin d) : ℝ := ∑ k, M.R k i

lemma R_mulVec_inv (M : Model d) (y : Fin d → ℝ) : M.R *ᵥ (M.R⁻¹ *ᵥ y) = y := by
  rw [mulVec_mulVec, mul_nonsing_inv _ (R_det_ne M), one_mulVec]

lemma R_mulVec_inj (M : Model d) {x y : Fin d → ℝ} (h : M.R *ᵥ x = M.R *ᵥ y) : x = y := by
  have := congrArg (fun z => M.R⁻¹ *ᵥ z) h
  simpa [mulVec_mulVec, nonsing_inv_mul _ (R_det_ne M)] using this

lemma R_uu (M : Model d) : M.R *ᵥ uu M = M.p := R_mulVec_inv M _
lemma R_ww (M : Model d) : M.R *ᵥ ww M = fun _ => 1 := R_mulVec_inv M _

lemma uu_nonneg (M : Model d) (i : Fin d) : 0 ≤ uu M i :=
  R_inv_mulVec_nonneg M _ M.p_nonneg i

lemma ww_nonneg (M : Model d) (i : Fin d) : 0 ≤ ww M i :=
  R_inv_mulVec_nonneg M _ (fun _ => zero_le_one) i

lemma uu_sum (M : Model d) : ∑ i, uu M i = 1 := M.mean_one

lemma row_split (M : Model d) (x : Fin d → ℝ) (i : Fin d) :
    (M.R *ᵥ x) i = M.v i * x i + ∑ j ∈ Finset.univ.erase i, M.R i j * x j := by
  simp only [mulVec, dotProduct]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), R_diag]

lemma offdiag_sum_nonpos (M : Model d) (x : Fin d → ℝ) (hx : ∀ j, 0 ≤ x j) (i : Fin d) :
    ∑ j ∈ Finset.univ.erase i, M.R i j * x j ≤ 0 :=
  Finset.sum_nonpos fun j hj =>
    mul_nonpos_of_nonpos_of_nonneg (R_offdiag_nonpos M i j (Finset.ne_of_mem_erase hj).symm) (hx j)

lemma ww_pos (M : Model d) (i : Fin d) : 0 < ww M i := by
  have h := congrFun (R_ww M) i
  rw [row_split] at h
  have := offdiag_sum_nonpos M _ (ww_nonneg M) i
  have hv := M.v_pos i
  by_contra hc; push Not at hc
  have : M.v i * ww M i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hv.le hc
  linarith

lemma p_zero_of_uu_zero (M : Model d) (i : Fin d) (h : uu M i = 0) : M.p i = 0 := by
  have e := congrFun (R_uu M) i
  rw [row_split, h, mul_zero, zero_add] at e
  have := offdiag_sum_nonpos M _ (uu_nonneg M) i
  linarith [M.p_nonneg i]

lemma NN_apply (M : Model d) (i j : Fin d) : NN M i j = M.R i j - M.p i * bb M j := by
  rw [NN, Matrix.mul_apply]
  simp only [Matrix.sub_apply, vecMulVec_apply, mul_one, sub_mul, Finset.sum_sub_distrib,
    one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, bb,
    Finset.mul_sum]

lemma NN_mulVec (M : Model d) (x : Fin d → ℝ) :
    NN M *ᵥ x = M.R *ᵥ x - (∑ k, (M.R *ᵥ x) k) • M.p := by
  funext i
  simp only [mulVec, dotProduct, NN_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, bb,
    sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

lemma bb_nonneg (M : Model d) (i : Fin d) : 0 ≤ bb M i := colsum_nonneg M i

lemma NN_offdiag (M : Model d) (i j : Fin d) (h : i ≠ j) : NN M i j ≤ 0 := by
  rw [NN_apply]
  have := R_offdiag_nonpos M i j h
  have := mul_nonneg (M.p_nonneg i) (bb_nonneg M j)
  linarith

lemma NN_colsum (M : Model d) (i : Fin d) : ∑ k, NN M k i = 0 := by
  simp only [NN_apply, Finset.sum_sub_distrib, ← Finset.sum_mul, M.p_sum, one_mul, bb, sub_self]

lemma NN_uu (M : Model d) : NN M *ᵥ uu M = 0 := by
  rw [NN_mulVec, R_uu, M.p_sum, one_smul, sub_self]

lemma NN_ker (M : Model d) (z : Fin d → ℝ) (h : NN M *ᵥ z = 0) :
    z = (∑ k, (M.R *ᵥ z) k) • uu M := by
  rw [NN_mulVec, sub_eq_zero] at h
  apply R_mulVec_inj M
  rw [mulVec_smul, R_uu]; exact h

/-! ### Kernel facts -/

/-- `x'RUx = 0` forces `u∘x = 0`. -/
lemma kerA1 (M : Model d) (x : Fin d → ℝ) (h0 : x ⬝ᵥ (M.R *ᵥ (uu M * x)) = 0) :
    uu M * x = 0 := by
  have hc : ∀ i, 0 ≤ (M.R *ᵥ uu M) i + uu M i * ∑ k, M.R k i := by
    intro i; rw [R_uu]
    exact add_nonneg (M.p_nonneg i) (mul_nonneg (uu_nonneg M i) (colsum_nonneg M i))
  obtain ⟨h1, h2⟩ := dirichlet_kernel M.R (uu M) x (R_offdiag_nonpos M) (uu_nonneg M) hc h0
  apply R_mulVec_inj M
  rw [mulVec_zero]
  funext i
  rw [h2 i, R_uu]
  have := h1 i
  rw [R_uu] at this
  have hp : x i ^ 2 * M.p i = 0 := by
    have a := mul_nonneg (sq_nonneg (x i)) (M.p_nonneg i)
    have b := mul_nonneg (sq_nonneg (x i)) (mul_nonneg (uu_nonneg M i) (colsum_nonneg M i))
    nlinarith
  show x i * M.p i = 0
  rcases mul_eq_zero.1 hp with h | h
  · rw [pow_eq_zero_iff (by norm_num) |>.1 h, zero_mul]
  · rw [h, mul_zero]

/-- `x'NUx = 0` forces `u∘x = c u`. -/
lemma kerA0 (M : Model d) (x : Fin d → ℝ) (h0 : x ⬝ᵥ (NN M *ᵥ (uu M * x)) = 0) :
    ∃ c : ℝ, uu M * x = c • uu M := by
  have hc : ∀ i, 0 ≤ (NN M *ᵥ uu M) i + uu M i * ∑ k, NN M k i := by
    intro i; rw [NN_uu, NN_colsum]; simp
  obtain ⟨-, h2⟩ := dirichlet_kernel (NN M) (uu M) x (NN_offdiag M) (uu_nonneg M) hc h0
  refine ⟨_, NN_ker M _ ?_⟩
  funext i
  rw [h2 i, NN_uu]; simp

/-- `x'RWx ≥ ½|x|²`. -/
lemma formW_ge (M : Model d) (x : Fin d → ℝ) :
    (1 / 2) * ∑ i, x i ^ 2 ≤ x ⬝ᵥ (M.R *ᵥ (ww M * x)) := by
  refine le_trans ?_ (dirichlet_ge M.R (ww M) x (R_offdiag_nonpos M) (ww_nonneg M))
  rw [R_ww]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
  have := mul_nonneg (ww_nonneg M i) (colsum_nonneg M i)
  nlinarith [sq_nonneg (x i)]

/-- `x'NUx ≥ 0`. -/
lemma formA0_nonneg (M : Model d) (x : Fin d → ℝ) : 0 ≤ x ⬝ᵥ (NN M *ᵥ (uu M * x)) := by
  refine le_trans ?_ (dirichlet_ge (NN M) (uu M) x (NN_offdiag M) (uu_nonneg M))
  rw [NN_uu]; simp [NN_colsum]

/-- `x'RUx ≥ 0`. -/
lemma formA1_nonneg (M : Model d) (x : Fin d → ℝ) : 0 ≤ x ⬝ᵥ (M.R *ᵥ (uu M * x)) := by
  refine le_trans ?_ (dirichlet_ge M.R (uu M) x (R_offdiag_nonpos M) (uu_nonneg M))
  rw [R_uu]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _)
    (add_nonneg (M.p_nonneg i) (mul_nonneg (uu_nonneg M i) (colsum_nonneg M i))))

end GPhNGIDiffusion.OccupationCLT.CQ


open Matrix

namespace GPhNGIDiffusion.OccupationCLT.CQ

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ}

lemma quad_smul (A : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) (x : Fin d → ℝ) :
    (t • x) ⬝ᵥ (A *ᵥ (t • x)) = t ^ 2 * (x ⬝ᵥ (A *ᵥ x)) := by
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring

lemma quad_cont (A : Matrix (Fin d) (Fin d) ℝ) : Continuous fun x : Fin d → ℝ => x ⬝ᵥ (A *ᵥ x) := by
  simp only [dotProduct, mulVec]
  fun_prop

/-- Perturbation of a nonnegative quadratic form by one that is positive on its null cone. -/
lemma pert (A B : Matrix (Fin d) (Fin d) ℝ) (S : Submodule ℝ (Fin d → ℝ))
    (hf : ∀ x ∈ S, 0 ≤ x ⬝ᵥ (A *ᵥ x))
    (hk : ∀ x ∈ S, x ≠ 0 → x ⬝ᵥ (A *ᵥ x) = 0 → 0 < x ⬝ᵥ (B *ᵥ x)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ x ∈ S, x ≠ 0 →
      0 < x ⬝ᵥ (A *ᵥ x) + ε * (x ⬝ᵥ (B *ᵥ x)) := by
  set K : Set (Fin d → ℝ) := {x | x ∈ S ∧ ‖x‖ = 1 ∧ x ⬝ᵥ (B *ᵥ x) ≤ 0} with hK
  have hSc : IsClosed (S : Set (Fin d → ℝ)) := S.closed_of_finiteDimensional
  have hKc : IsCompact K := by
    have h1 : IsCompact (Metric.sphere (0 : Fin d → ℝ) 1) := isCompact_sphere 0 1
    refine h1.of_isClosed_subset ?_ ?_
    · refine hSc.inter ((isClosed_eq continuous_norm continuous_const).inter
        (isClosed_le (quad_cont B) continuous_const))
    · intro x hx; simpa using hx.2.1
  -- normalization
  have hnorm : ∀ x ∈ S, x ≠ 0 → x ⬝ᵥ (B *ᵥ x) ≤ 0 → ‖x‖⁻¹ • x ∈ K := by
    intro x hx hx0 hB
    have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
    refine ⟨S.smul_mem _ hx, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'], ?_⟩
    rw [quad_smul]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hB
  have hscale : ∀ (x : Fin d → ℝ), x ≠ 0 → ∀ ε : ℝ,
      x ⬝ᵥ (A *ᵥ x) + ε * (x ⬝ᵥ (B *ᵥ x)) = ‖x‖ ^ 2 *
        ((‖x‖⁻¹ • x) ⬝ᵥ (A *ᵥ (‖x‖⁻¹ • x)) + ε * ((‖x‖⁻¹ • x) ⬝ᵥ (B *ᵥ (‖x‖⁻¹ • x)))) := by
    intro x hx0 ε
    have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
    rw [quad_smul, quad_smul]
    field_simp
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · refine ⟨1, one_pos, fun ε hε _ x hx hx0 => ?_⟩
    have hB : 0 < x ⬝ᵥ (B *ᵥ x) := by
      by_contra hc; push Not at hc
      have := hnorm x hx hx0 hc
      rw [hKe] at this; exact this
    have := hf x hx
    positivity
  · obtain ⟨y, hyK, hymin⟩ := hKc.exists_isMinOn hKne (quad_cont A).continuousOn
    set a := y ⬝ᵥ (A *ᵥ y)
    have ha : 0 < a := by
      rcases (hf y hyK.1).lt_or_eq with h | h
      · exact h
      · exfalso
        have hy0 : y ≠ 0 := by intro h0; have := hyK.2.1; rw [h0, norm_zero] at this; norm_num at this
        have := hk y hyK.1 hy0 h.symm
        linarith [hyK.2.2]
    obtain ⟨Mb, hMb⟩ := hKc.exists_bound_of_continuousOn (quad_cont B).continuousOn
    have hMb0 : 0 ≤ Mb := le_trans (norm_nonneg _) (hMb y hyK)
    refine ⟨a / (Mb + 1), by positivity, fun ε hε hε0 x hx hx0 => ?_⟩
    rcases lt_or_ge 0 (x ⬝ᵥ (B *ᵥ x)) with hB | hB
    · have := hf x hx; positivity
    · have hzK := hnorm x hx hx0 hB
      set z := ‖x‖⁻¹ • x
      have h1 : a ≤ z ⬝ᵥ (A *ᵥ z) := hymin hzK
      have h2 : -Mb ≤ z ⬝ᵥ (B *ᵥ z) := by
        have := hMb z hzK; rw [Real.norm_eq_abs] at this; linarith [neg_abs_le (z ⬝ᵥ (B *ᵥ z))]
      have h3 : ε * Mb ≤ a / (Mb + 1) * Mb := mul_le_mul_of_nonneg_right hε0 hMb0
      have h4 : a / (Mb + 1) * Mb < a := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
      have h5 : 0 < z ⬝ᵥ (A *ᵥ z) + ε * (z ⬝ᵥ (B *ᵥ z)) := by nlinarith
      rw [hscale x hx0 ε]
      have : 0 < ‖x‖ := norm_pos_iff.2 hx0
      positivity

/-! ### The matrix `Z = (I − ue')W(I − eu')` -/

def ee (d : ℕ) : Fin d → ℝ := fun _ => 1

noncomputable def ZZ (M : Model d) : Matrix (Fin d) (Fin d) ℝ :=
  (1 - vecMulVec (uu M) (ee d)) * diagonal (ww M) * (1 - vecMulVec (ee d) (uu M))

lemma one_sub_vmv_mulVec (a b x : Fin d → ℝ) :
    (1 - vecMulVec a b) *ᵥ x = x - (b ⬝ᵥ x) • a := by
  rw [sub_mulVec, one_mulVec]
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, vecMulVec_apply,
    Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

lemma diag_mulVec (u x : Fin d → ℝ) : diagonal u *ᵥ x = u * x := by
  funext i; simp [mulVec_diagonal]

lemma ZZ_mulVec (M : Model d) (x : Fin d → ℝ) :
    ZZ M *ᵥ x = ww M * (x - (uu M ⬝ᵥ x) • ee d) -
      (ee d ⬝ᵥ (ww M * (x - (uu M ⬝ᵥ x) • ee d))) • uu M := by
  rw [ZZ, ← mulVec_mulVec, ← mulVec_mulVec, one_sub_vmv_mulVec, diag_mulVec,
    one_sub_vmv_mulVec]

lemma ee_dot (x : Fin d → ℝ) : ee d ⬝ᵥ x = ∑ i, x i := by simp [ee, dotProduct]

lemma uu_dot_ee (M : Model d) : uu M ⬝ᵥ ee d = 1 := by
  simpa [ee, dotProduct] using uu_sum M

lemma ZZ_ee (M : Model d) : ZZ M *ᵥ ee d = 0 := by
  rw [ZZ_mulVec, uu_dot_ee, one_smul, sub_self, mul_zero, dotProduct_zero, zero_smul, sub_zero]

lemma ZZ_quad (M : Model d) (x : Fin d → ℝ) :
    x ⬝ᵥ (ZZ M *ᵥ x) = ∑ i, ww M i * (x i - uu M ⬝ᵥ x) ^ 2 := by
  rw [ZZ_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  simp only [dotProduct, Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ee, mul_one,
    one_mul]
  have : ∑ i, x i * uu M i = ∑ i, uu M i * x i := Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [this]
  set c := ∑ i, uu M i * x i
  have e : ∑ i, x i * (ww M i * (x i - c)) - (∑ i, ww M i * (x i - c)) * c =
      ∑ i, ww M i * (x i - c) ^ 2 := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  exact e

lemma ZZ_symm (M : Model d) : (ZZ M)ᵀ = ZZ M := by
  rw [ZZ, transpose_mul, transpose_mul, transpose_sub, transpose_sub, transpose_one,
    transpose_vecMulVec, transpose_vecMulVec, diagonal_transpose, Matrix.mul_assoc]

/-- On vectors with `u∘x = 0`, both `x'RZx` and `x'NZx` equal `x'RWx`. -/
lemma uu_dot_of (M : Model d) (x : Fin d → ℝ) (h : uu M * x = 0) : uu M ⬝ᵥ x = 0 := by
  have : ∀ i, uu M i * x i = 0 := fun i => congrFun h i
  simp [dotProduct, this]

lemma p_dot_of (M : Model d) (x : Fin d → ℝ) (h : uu M * x = 0) : x ⬝ᵥ M.p = 0 := by
  simp only [dotProduct]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi : uu M i * x i = 0 := congrFun h i
  rcases mul_eq_zero.1 hi with h0 | h0
  · rw [p_zero_of_uu_zero M i h0, mul_zero]
  · rw [h0, zero_mul]

lemma RZ_quad (M : Model d) (x : Fin d → ℝ) (h : uu M * x = 0) :
    x ⬝ᵥ ((M.R * ZZ M) *ᵥ x) = x ⬝ᵥ (M.R *ᵥ (ww M * x)) := by
  rw [← mulVec_mulVec, ZZ_mulVec, uu_dot_of M x h, zero_smul, sub_zero, mulVec_sub,
    mulVec_smul, R_uu, dotProduct_sub, dotProduct_smul, p_dot_of M x h, smul_zero, sub_zero]

lemma NZ_quad (M : Model d) (x : Fin d → ℝ) (h : uu M * x = 0) :
    x ⬝ᵥ ((NN M * ZZ M) *ᵥ x) = x ⬝ᵥ (M.R *ᵥ (ww M * x)) := by
  rw [← mulVec_mulVec, ZZ_mulVec, uu_dot_of M x h, zero_smul, sub_zero, mulVec_sub,
    mulVec_smul, NN_uu, smul_zero, sub_zero, NN_mulVec, dotProduct_sub, dotProduct_smul,
    p_dot_of M x h, smul_zero, sub_zero]

lemma sum_sq_pos (x : Fin d → ℝ) (hx : x ≠ 0) : 0 < ∑ i, x i ^ 2 := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h; push Not at h; exact hx (funext h)
  exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (fun j _ => sq_nonneg (x j))
    (Finset.mem_univ i))

end GPhNGIDiffusion.OccupationCLT.CQ


open Matrix

namespace GPhNGIDiffusion.OccupationCLT.CQ

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ}

lemma ee_dot_NN (M : Model d) (y : Fin d → ℝ) : ee d ⬝ᵥ (NN M *ᵥ y) = 0 := by
  rw [ee_dot]
  simp only [mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.sum_mul, NN_colsum, zero_mul]

lemma uu_mul_ee (M : Model d) : uu M * ee d = uu M := by
  funext i; simp [ee]

/-- The subspace `{x : u'x = 0}`. -/
noncomputable def Su (M : Model d) : Submodule ℝ (Fin d → ℝ) where
  carrier := {x | uu M ⬝ᵥ x = 0}
  add_mem' := by intro a b ha hb; simp only [Set.mem_setOf_eq, dotProduct_add] at *; rw [ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' := by intro c x hx; simp only [Set.mem_setOf_eq, dotProduct_smul] at *; rw [hx, smul_zero]

lemma formA1_eq (M : Model d) (x : Fin d → ℝ) :
    x ⬝ᵥ ((M.R * diagonal (uu M)) *ᵥ x) = x ⬝ᵥ (M.R *ᵥ (uu M * x)) := by
  rw [← mulVec_mulVec, diag_mulVec]

lemma formA0_eq (M : Model d) (x : Fin d → ℝ) :
    x ⬝ᵥ ((NN M * diagonal (uu M)) *ᵥ x) = x ⬝ᵥ (NN M *ᵥ (uu M * x)) := by
  rw [← mulVec_mulVec, diag_mulVec]

lemma pertA1 (M : Model d) : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ x, x ≠ 0 →
    0 < x ⬝ᵥ ((M.R * diagonal (uu M)) *ᵥ x) + ε * (x ⬝ᵥ ((M.R * ZZ M) *ᵥ x)) := by
  obtain ⟨ε₀, h0, h⟩ := pert (M.R * diagonal (uu M)) (M.R * ZZ M) ⊤
    (fun x _ => by rw [formA1_eq]; exact formA1_nonneg M x)
    (fun x _ hx hf => by
      rw [formA1_eq] at hf
      have hk := kerA1 M x hf
      rw [RZ_quad M x hk]
      exact lt_of_lt_of_le (by have := sum_sq_pos x hx; positivity) (formW_ge M x))
  exact ⟨ε₀, h0, fun ε hε hε0 x hx => h ε hε hε0 x Submodule.mem_top hx⟩

lemma pertA0 (M : Model d) : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ x ∈ Su M, x ≠ 0 →
    0 < x ⬝ᵥ ((NN M * diagonal (uu M)) *ᵥ x) + ε * (x ⬝ᵥ ((NN M * ZZ M) *ᵥ x)) := by
  refine pert (NN M * diagonal (uu M)) (NN M * ZZ M) (Su M)
    (fun x _ => by rw [formA0_eq]; exact formA0_nonneg M x) (fun x hxS hx hf => ?_)
  rw [formA0_eq] at hf
  obtain ⟨c, hc⟩ := kerA0 M x hf
  have hxS' : uu M ⬝ᵥ x = 0 := hxS
  have hc0 : c = 0 := by
    have e1 : uu M ⬝ᵥ x = ∑ i, (uu M * x) i := by simp [dotProduct]
    rw [hc] at e1
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, uu_sum, mul_one] at e1
    rw [← e1, hxS']
  rw [hc0, zero_smul] at hc
  rw [NZ_quad M x hc]
  exact lt_of_lt_of_le (by have := sum_sq_pos x hx; positivity) (formW_ge M x)

/-- The dual matrix `X = U + εZ`. -/
noncomputable def XX (M : Model d) (ε : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  diagonal (uu M) + ε • ZZ M

lemma XX_symm (M : Model d) (ε : ℝ) : (XX M ε)ᵀ = XX M ε := by
  rw [XX, transpose_add, transpose_smul, ZZ_symm, diagonal_transpose]

lemma XX_quad (M : Model d) (ε : ℝ) (x : Fin d → ℝ) :
    x ⬝ᵥ (XX M ε *ᵥ x) = ∑ i, uu M i * x i ^ 2 + ε * ∑ i, ww M i * (x i - uu M ⬝ᵥ x) ^ 2 := by
  rw [XX, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul, ZZ_quad,
    diag_mulVec]
  congr 1
  simp only [dotProduct, Pi.mul_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma XX_posDef (M : Model d) (ε : ℝ) (hε : 0 < ε) : (XX M ε).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, XX_symm]
  · simp only [star_trivial]
    rw [XX_quad]
    have h1 : 0 ≤ ∑ i, uu M i * x i ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (uu_nonneg M i) (sq_nonneg _)
    have h2 : 0 ≤ ∑ i, ww M i * (x i - uu M ⬝ᵥ x) ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (ww_nonneg M i) (sq_nonneg _)
    rcases h1.lt_or_eq with h1 | h1
    · positivity
    · rw [← h1, zero_add]
      apply mul_pos hε
      have hz : ∀ i, uu M i * x i ^ 2 = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (uu_nonneg M i)
          (sq_nonneg _)).1 h1.symm i (Finset.mem_univ _)
      have hux : uu M * x = 0 := by
        funext i
        have := hz i
        show uu M i * x i = 0
        rcases mul_eq_zero.1 this with h | h
        · rw [h, zero_mul]
        · rw [pow_eq_zero_iff (by norm_num) |>.1 h, mul_zero]
      rw [uu_dot_of M x hux]
      simp only [sub_zero]
      by_contra hc
      push Not at hc
      have h2 : ∑ i, ww M i * x i ^ 2 = 0 := le_antisymm hc
        (Finset.sum_nonneg fun i _ => mul_nonneg (ww_nonneg M i) (sq_nonneg _))
      have : ∀ i, ww M i * x i ^ 2 = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (ww_nonneg M i)
          (sq_nonneg _)).1 h2 i (Finset.mem_univ _)
      apply hx; funext i
      rcases mul_eq_zero.1 (this i) with h | h
      · exact absurd h (ww_pos M i).ne'
      · exact pow_eq_zero_iff (by norm_num) |>.1 h

lemma quad_transpose (B : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    x ⬝ᵥ (Bᵀ *ᵥ x) = x ⬝ᵥ (B *ᵥ x) := by
  rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]

/-- Quadratic form of `AX + XA'` for symmetric `X`. -/
lemma sym_quad (A X : Matrix (Fin d) (Fin d) ℝ) (hX : Xᵀ = X) (x : Fin d → ℝ) :
    x ⬝ᵥ ((A * X + X * Aᵀ) *ᵥ x) = 2 * (x ⬝ᵥ ((A * X) *ᵥ x)) := by
  have : x ⬝ᵥ ((X * Aᵀ) *ᵥ x) = x ⬝ᵥ ((A * X) *ᵥ x) := by
    rw [← quad_transpose (X * Aᵀ) x, transpose_mul, transpose_transpose, hX]
  rw [add_mulVec, dotProduct_add, this]; ring

lemma S0X_posDef (M : Model d) (ε : ℝ)
    (hA : ∀ x, x ≠ 0 → 0 < x ⬝ᵥ ((M.R * diagonal (uu M)) *ᵥ x) +
      ε * (x ⬝ᵥ ((M.R * ZZ M) *ᵥ x))) :
    (M.R * XX M ε + XX M ε * M.Rᵀ).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_add, transpose_mul,
      transpose_mul, transpose_transpose, XX_symm, add_comm]
  · simp only [star_trivial]
    rw [sym_quad _ _ (XX_symm M ε), XX, Matrix.mul_add, Matrix.mul_smul, add_mulVec,
      smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have := hA x hx
    linarith

lemma S1X_posSemidef (M : Model d) (ε : ℝ)
    (hA : ∀ x ∈ Su M, x ≠ 0 → 0 < x ⬝ᵥ ((NN M * diagonal (uu M)) *ᵥ x) +
      ε * (x ⬝ᵥ ((NN M * ZZ M) *ᵥ x))) :
    (NN M * XX M ε + XX M ε * (NN M)ᵀ).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_add, transpose_mul,
      transpose_mul, transpose_transpose, XX_symm, add_comm]
  · simp only [star_trivial]
    rw [sym_quad _ _ (XX_symm M ε), XX, Matrix.mul_add, Matrix.mul_smul, add_mulVec,
      smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    set t := uu M ⬝ᵥ x
    set h := x - t • ee d
    have hS : h ∈ Su M := by
      show uu M ⬝ᵥ h = 0
      rw [dotProduct_sub, dotProduct_smul, uu_dot_ee, smul_eq_mul, mul_one, sub_self]
    have hx : x = h + t • ee d := by rw [sub_add_cancel]
    have hf : x ⬝ᵥ ((NN M * diagonal (uu M)) *ᵥ x) = h ⬝ᵥ ((NN M * diagonal (uu M)) *ᵥ h) := by
      rw [formA0_eq, formA0_eq]
      conv_lhs => rw [hx]
      rw [mul_add, mul_smul_comm, uu_mul_ee, mulVec_add, mulVec_smul, NN_uu, smul_zero, add_zero,
        add_dotProduct, smul_dotProduct, ee_dot_NN, smul_zero, add_zero]
    have hg : x ⬝ᵥ ((NN M * ZZ M) *ᵥ x) = h ⬝ᵥ ((NN M * ZZ M) *ᵥ h) := by
      conv_lhs => rw [hx]
      rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_add, mulVec_smul, ZZ_ee, smul_zero, add_zero,
        add_dotProduct, smul_dotProduct, ee_dot_NN, smul_zero, add_zero]
    rw [hf, hg]
    by_cases h0 : h = 0
    · rw [h0]; simp
    · have := hA h hS h0
      linarith

lemma conj_eq (A X : Matrix (Fin d) (Fin d) ℝ) (hX : IsUnit X.det) (hS : (X⁻¹)ᴴ = X⁻¹) :
    (X⁻¹)ᴴ * (A * X + X * Aᵀ) * X⁻¹ = X⁻¹ * A + Aᵀ * X⁻¹ := by
  rw [hS, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ X,
    mul_nonsing_inv _ hX, Matrix.mul_one, ← Matrix.mul_assoc, nonsing_inv_mul _ hX,
    Matrix.one_mul]

theorem dg_cqlf_proof (M : Model d) :
    ∃ Q : Matrix (Fin d) (Fin d) ℝ, Q.PosDef ∧ (Q * M.R + M.Rᵀ * Q).PosDef ∧
      (Q * NN M + (NN M)ᵀ * Q).PosSemidef := by
  obtain ⟨ε₁, h1, hA1⟩ := pertA1 M
  obtain ⟨ε₂, h2, hA0⟩ := pertA0 M
  set ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min h1 h2
  have hX := XX_posDef M ε hε
  have hS0 := S0X_posDef M ε fun x hx => hA1 ε hε (min_le_left _ _) x hx
  have hS1 := S1X_posSemidef M ε fun x hxS hx => hA0 ε hε (min_le_right _ _) x hxS hx
  have hdet : IsUnit (XX M ε).det := hX.isUnit.map Matrix.detMonoidHom |> fun h => by
    simpa using h
  have hH : ((XX M ε)⁻¹)ᴴ = (XX M ε)⁻¹ := hX.isHermitian.inv
  have hinj : Function.Injective ((XX M ε)⁻¹).mulVec :=
    mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (by
      rw [det_nonsing_inv]; exact hdet.ringInverse))
  refine ⟨(XX M ε)⁻¹, hX.inv, ?_, ?_⟩
  · rw [← conj_eq M.R (XX M ε) hdet hH]
    exact hS0.conjTranspose_mul_mul_same hinj
  · rw [← conj_eq (NN M) (XX M ε) hdet hH]
    exact hS1.conjTranspose_mul_mul_same _

end GPhNGIDiffusion.OccupationCLT.CQ


open Matrix

theorem solution {d : ℕ} (M : GPhNGIDiffusion.OccupationCLT.Model d) :
    ∃ Q : Matrix (Fin d) (Fin d) ℝ, Q.PosDef ∧ (Q * M.R + M.Rᵀ * Q).PosDef ∧
      (Q * ((1 - vecMulVec M.p (fun _ => (1 : ℝ))) * M.R) +
        ((1 - vecMulVec M.p (fun _ => (1 : ℝ))) * M.R)ᵀ * Q).PosSemidef :=
  GPhNGIDiffusion.OccupationCLT.CQ.dg_cqlf_proof M
