-- Prove2me | solution 1 for BosonicResources.gaussian_quadratic_moment
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-11-27T07:44:10.600163+00:00
-- url     : https://prove2.me/submissions/4e19aee2-c1be-4240-af44-8e2f01887bb9

import Mathlib

open MeasureTheory
open scoped Matrix

/-!
# Second moments of a centred Gaussian with a general positive definite quadratic form

Solution of `BosonicResources.gaussian_quadratic_moment`:

`∫_{ℝ^ι} x_a x_c exp(−½ xᵀAx) dx = √((2π)^{|ι|} / det A) · (A⁻¹)_{ac}`.

* `spectral_real`, `spectral_posDef`: the spectral theorem in real matrix form, `A = U diag(l) Uᵀ` with
  `U Uᵀ = Uᵀ U = 1` and all `lᵢ > 0`.
* `orth_measurePreserving`, `orth_measurableEmbedding`, `integral_orth`, `integrable_orth`: the change of
  variables `x = U y` preserves Lebesgue measure on `ι → ℝ` (`|det U| = 1`).
* `quadForm_conj`, `inv_conj`, `det_conj`: quadratic form, inverse and determinant of `U diag(l) Uᵀ`.
* `gauss0`, `gauss1`, `gauss2`: the one-dimensional moments `∫ tᵏ exp(−l t²/2) dt` for `k = 0, 1, 2`
  (`√(2π/l)`, `0` by oddness, `√(2π/l)/l` by integration by parts).
* `diag_moment`: the diagonal case `∫ yᵢ yⱼ exp(−½ ∑ₖ lₖ yₖ²) dy = δᵢⱼ lᵢ⁻¹ ∏ₖ √(2π/lₖ)`, by Fubini for
  products.
* `prod_sqrt_const`: `∏ᵢ √(2π/lᵢ) = √((2π)^{|ι|} / ∏ᵢ lᵢ)`.
-/

noncomputable section

/-- Real spectral theorem in matrix form: a symmetric real matrix is `U diag(λ) Uᵀ` with `U` orthogonal. -/
private lemma spectral_real {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (hA : A.IsHermitian) :
    ∃ U : Matrix ι ι ℝ, U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
  refine ⟨(hA.eigenvectorUnitary : Matrix ι ι ℝ), ?_, ?_, ?_⟩
  · have h := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  · have h := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  · have h := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at h
    simpa using h

/-- Spectral decomposition of a positive definite real matrix, with abstract data. -/
private lemma spectral_posDef {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (hA : A.PosDef) :
    ∃ (U : Matrix ι ι ℝ) (l : ι → ℝ), (∀ i, 0 < l i) ∧ U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧
      A = U * Matrix.diagonal l * Uᵀ := by
  obtain ⟨U, hU, hU', hAU⟩ := spectral_real A hA.isHermitian
  exact ⟨U, _, hA.eigenvalues_pos, hU, hU', hAU⟩

/-- The quadratic form of `U diag(d) Uᵀ`. -/
private lemma quadForm_conj {ι : Type} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℝ) (d : ι → ℝ)
    (x : ι → ℝ) :
    x ⬝ᵥ ((U * Matrix.diagonal d * Uᵀ) *ᵥ x) = ∑ i, d i * ((Uᵀ *ᵥ x) i) ^ 2 := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The inverse of `U diag(l) Uᵀ` for an orthogonal `U`. -/
private lemma inv_conj {ι : Type} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℝ) (hU : U * Uᵀ = 1)
    (hU' : Uᵀ * U = 1) (l : ι → ℝ) (hl : ∀ i, l i ≠ 0) :
    (U * Matrix.diagonal l * Uᵀ)⁻¹ = U * Matrix.diagonal (fun i => (l i)⁻¹) * Uᵀ := by
  apply Matrix.inv_eq_right_inv
  calc U * Matrix.diagonal l * Uᵀ * (U * Matrix.diagonal (fun i => (l i)⁻¹) * Uᵀ)
      = U * (Matrix.diagonal l * (Uᵀ * U) * Matrix.diagonal (fun i => (l i)⁻¹)) * Uᵀ := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [hU', Matrix.mul_one, Matrix.diagonal_mul_diagonal]
        have : (fun i => l i * (l i)⁻¹) = fun _ => (1 : ℝ) := by
          funext i; exact mul_inv_cancel₀ (hl i)
        rw [this, Matrix.diagonal_one, Matrix.mul_one, hU]

/-- The determinant of `U diag(l) Uᵀ` for an orthogonal `U`. -/
private lemma det_conj {ι : Type} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℝ) (hU : U * Uᵀ = 1)
    (l : ι → ℝ) : (U * Matrix.diagonal l * Uᵀ).det = ∏ i, l i := by
  have hdet : U.det * U.det = 1 := by
    have h := congrArg Matrix.det hU
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose]
  calc U.det * (∏ i, l i) * U.det = (U.det * U.det) * ∏ i, l i := by ring
    _ = ∏ i, l i := by rw [hdet, one_mul]

/-- An orthogonal matrix acts on `ℝ^ι` by a Lebesgue measure preserving map. -/
private lemma orth_measurePreserving {ι : Type} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℝ)
    (hU : U * Uᵀ = 1) :
    MeasurePreserving (fun y : ι → ℝ => U *ᵥ y) volume volume := by
  have hdet : U.det * U.det = 1 := by
    have h := congrArg Matrix.det hU
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  have hne : U.det ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hdet
    exact zero_ne_one hdet
  have habs : |U.det⁻¹| = 1 := by
    have h1 : |U.det| * |U.det| = 1 := by rw [← abs_mul, hdet, abs_one]
    have h2 : |U.det| = 1 := by nlinarith [abs_nonneg U.det]
    rw [abs_inv, h2, inv_one]
  have hmap := Real.map_matrix_volume_pi_eq_smul_volume_pi hne
  rw [habs, ENNReal.ofReal_one, one_smul] at hmap
  have hfun : (fun y : ι → ℝ => U *ᵥ y) = ⇑(Matrix.toLin' U) := by
    funext y
    rw [Matrix.toLin'_apply]
  rw [hfun]
  exact ⟨(Matrix.toLin' U).continuous_of_finiteDimensional.measurable, hmap⟩

/-- An orthogonal matrix acts on `ℝ^ι` by a measurable embedding. -/
private lemma orth_measurableEmbedding {ι : Type} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℝ)
    (hU : U * Uᵀ = 1) (hU' : Uᵀ * U = 1) :
    MeasurableEmbedding (fun y : ι → ℝ => U *ᵥ y) := by
  have hc : ∀ M : Matrix ι ι ℝ, Measurable (fun y : ι → ℝ => M *ᵥ y) := fun M => by
    have hfun : (fun y : ι → ℝ => M *ᵥ y) = ⇑(Matrix.toLin' M) := by
      funext y
      rw [Matrix.toLin'_apply]
    rw [hfun]
    exact (Matrix.toLin' M).continuous_of_finiteDimensional.measurable
  let e : (ι → ℝ) ≃ᵐ (ι → ℝ) :=
    { toFun := fun y => U *ᵥ y
      invFun := fun x => Uᵀ *ᵥ x
      left_inv := fun y => by simp [Matrix.mulVec_mulVec, hU']
      right_inv := fun x => by simp [Matrix.mulVec_mulVec, hU]
      measurable_toFun := hc U
      measurable_invFun := hc Uᵀ }
  exact e.measurableEmbedding

/-- Orthogonal change of variables in a Lebesgue integral over `ℝ^ι`. -/
private lemma integral_orth {ι : Type} [Fintype ι] [DecidableEq ι] {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (U : Matrix ι ι ℝ) (hU : U * Uᵀ = 1) (hU' : Uᵀ * U = 1) (g : (ι → ℝ) → E) :
    ∫ y : ι → ℝ, g (U *ᵥ y) = ∫ x : ι → ℝ, g x :=
  (orth_measurePreserving U hU).integral_comp (orth_measurableEmbedding U hU hU') g

/-- Integrability is invariant under an orthogonal change of variables. -/
private lemma integrable_orth {ι : Type} [Fintype ι] [DecidableEq ι] {E : Type} [NormedAddCommGroup E]
    (U : Matrix ι ι ℝ) (hU : U * Uᵀ = 1) (hU' : Uᵀ * U = 1) (g : (ι → ℝ) → E) :
    Integrable (fun y : ι → ℝ => g (U *ᵥ y)) ↔ Integrable g :=
  (orth_measurePreserving U hU).integrable_comp_emb (orth_measurableEmbedding U hU hU')

/-- The normalisation constant: `∏ᵢ √(2π/lᵢ) = √((2π)^n / ∏ᵢ lᵢ)`. -/
private lemma prod_sqrt_const {ι : Type} [Fintype ι] (l : ι → ℝ) (hl : ∀ i, 0 < l i) :
    ∏ i, Real.sqrt (2 * Real.pi / l i) = Real.sqrt ((2 * Real.pi) ^ Fintype.card ι / ∏ i, l i) := by
  rw [← Real.sqrt_prod _ (fun i _ => (div_pos (by positivity) (hl i)).le), Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ]

/-- One-dimensional Gaussian: zeroth moment. -/
private lemma gauss0 (l : ℝ) (hl : 0 < l) :
    Integrable (fun t : ℝ => Real.exp (-(1 / 2) * (l * t ^ 2))) ∧
    ∫ t : ℝ, Real.exp (-(1 / 2) * (l * t ^ 2)) = Real.sqrt (2 * Real.pi / l) := by
  have hfun : (fun t : ℝ => Real.exp (-(1 / 2) * (l * t ^ 2))) =
      fun t : ℝ => Real.exp (-(l / 2) * t ^ 2) := by
    funext t
    congr 1
    ring
  rw [hfun]
  refine ⟨integrable_exp_neg_mul_sq (half_pos hl), ?_⟩
  rw [integral_gaussian]
  congr 1
  field_simp

/-- One-dimensional Gaussian: the first moment vanishes (odd integrand). -/
private lemma gauss1 (l : ℝ) (hl : 0 < l) :
    Integrable (fun t : ℝ => t * Real.exp (-(1 / 2) * (l * t ^ 2))) ∧
    ∫ t : ℝ, t * Real.exp (-(1 / 2) * (l * t ^ 2)) = 0 := by
  have hfun : (fun t : ℝ => t * Real.exp (-(1 / 2) * (l * t ^ 2))) =
      fun t : ℝ => t * Real.exp (-(l / 2) * t ^ 2) := by
    funext t
    congr 2
    ring
  refine ⟨hfun ▸ integrable_mul_exp_neg_mul_sq (half_pos hl), ?_⟩
  have h := integral_neg_eq_self (fun t : ℝ => t * Real.exp (-(1 / 2) * (l * t ^ 2))) volume
  have h2 : (fun t : ℝ => -t * Real.exp (-(1 / 2) * (l * (-t) ^ 2))) =
      fun t : ℝ => -(t * Real.exp (-(1 / 2) * (l * t ^ 2))) := by
    funext t
    rw [neg_sq, neg_mul]
  rw [h2, integral_neg] at h
  linarith

/-- One-dimensional Gaussian: second moment, by integration by parts. -/
private lemma gauss2 (l : ℝ) (hl : 0 < l) :
    Integrable (fun t : ℝ => t * (t * Real.exp (-(1 / 2) * (l * t ^ 2)))) ∧
    ∫ t : ℝ, t * (t * Real.exp (-(1 / 2) * (l * t ^ 2))) = 1 / l * Real.sqrt (2 * Real.pi / l) := by
  have hint : Integrable (fun t : ℝ => t * (t * Real.exp (-(1 / 2) * (l * t ^ 2)))) := by
    have h := integrable_rpow_mul_exp_neg_mul_sq (half_pos hl) (s := 2) (by norm_num)
    refine h.congr (Filter.Eventually.of_forall fun t => ?_)
    simp only [Real.rpow_two]
    have : -(l / 2) * t ^ 2 = -(1 / 2) * (l * t ^ 2) := by ring
    rw [this]
    ring
  refine ⟨hint, ?_⟩
  obtain ⟨h0i, h0v⟩ := gauss0 l hl
  obtain ⟨h1i, -⟩ := gauss1 l hl
  -- integration by parts with `u = t`, `v = -(1/l) exp(-l t²/2)`
  have hv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => -(1 / l) * Real.exp (-(1 / 2) * (l * t ^ 2)))
      (x * Real.exp (-(1 / 2) * (l * x ^ 2))) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => -(1 / 2) * (l * t ^ 2)) (-(1 / 2) * (l * (2 * x))) x := by
      have := ((hasDerivAt_pow 2 x).const_mul l).const_mul (-(1 / 2) : ℝ)
      simpa using this
    have h2 := (h1.exp).const_mul (-(1 / l))
    refine h2.congr_deriv ?_
    field_simp
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable (u := fun t : ℝ => t)
    (u' := fun _ : ℝ => (1 : ℝ))
    (v := fun t : ℝ => -(1 / l) * Real.exp (-(1 / 2) * (l * t ^ 2)))
    (v' := fun t : ℝ => t * Real.exp (-(1 / 2) * (l * t ^ 2)))
    (fun x _ => hasDerivAt_id x) (fun x _ => hv x) hint
    (by
      have := h0i.const_mul (-(1 / l))
      refine this.congr (Filter.Eventually.of_forall fun t => ?_)
      simp)
    (by
      have := h1i.const_mul (-(1 / l))
      refine this.congr (Filter.Eventually.of_forall fun t => ?_)
      simp only [Pi.mul_apply]
      ring)
  rw [key]
  simp only [one_mul]
  rw [integral_const_mul, h0v]
  ring

/-- Integrability of the one-dimensional factors `t^{[p]+[q]} exp(-l t²/2)`. -/
private lemma gauss_int (l : ℝ) (hl : 0 < l) (p q : Prop) [Decidable p] [Decidable q] :
    Integrable (fun t : ℝ =>
      (if p then t else 1) * ((if q then t else 1) * Real.exp (-(1 / 2) * (l * t ^ 2)))) := by
  by_cases hp : p <;> by_cases hq : q <;> simp only [hp, hq, if_true, if_false, one_mul]
  · exact (gauss2 l hl).1
  · exact (gauss1 l hl).1
  · exact (gauss1 l hl).1
  · exact (gauss0 l hl).1

/-- The diagonal case of the second moments. -/
private lemma diag_moment {ι : Type} [Fintype ι] [DecidableEq ι] (l : ι → ℝ) (hl : ∀ i, 0 < l i)
    (i j : ι) :
    Integrable (fun y : ι → ℝ => y i * y j * Real.exp (-(1 / 2) * ∑ k, l k * y k ^ 2)) ∧
    ∫ y : ι → ℝ, y i * y j * Real.exp (-(1 / 2) * ∑ k, l k * y k ^ 2) =
      (if i = j then 1 / l i else 0) * ∏ k, Real.sqrt (2 * Real.pi / l k) := by
  -- the integrand is a product of functions of one coordinate each
  have hfun : (fun y : ι → ℝ => y i * y j * Real.exp (-(1 / 2) * ∑ k, l k * y k ^ 2)) =
      fun y : ι → ℝ => ∏ k, ((if k = i then y k else 1) *
        ((if k = j then y k else 1) * Real.exp (-(1 / 2) * (l k * y k ^ 2)))) := by
    funext y
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq',
      ← Real.exp_sum, ← Finset.mul_sum]
    simp [mul_assoc]
  rw [hfun]
  refine ⟨Integrable.fintype_prod (f := fun k (t : ℝ) => (if k = i then t else 1) *
    ((if k = j then t else 1) * Real.exp (-(1 / 2) * (l k * t ^ 2))))
    (fun k => gauss_int (l k) (hl k) _ _), ?_⟩
  rw [integral_fintype_prod_volume_eq_prod (f := fun k (t : ℝ) => (if k = i then t else 1) *
    ((if k = j then t else 1) * Real.exp (-(1 / 2) * (l k * t ^ 2))))]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    have hk : ∀ k, ∫ t : ℝ, (if k = i then t else 1) *
        ((if k = i then t else 1) * Real.exp (-(1 / 2) * (l k * t ^ 2))) =
        (if k = i then 1 / l i else 1) * Real.sqrt (2 * Real.pi / l k) := by
      intro k
      by_cases hki : k = i
      · subst hki
        simp only [if_true]
        exact (gauss2 (l k) (hl k)).2
      · simp only [hki, if_false, one_mul]
        exact (gauss0 (l k) (hl k)).2
    simp_rw [hk]
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
    simp
  · rw [if_neg hij, zero_mul]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp only [if_true, if_neg hij, one_mul]
    exact (gauss1 (l i) (hl i)).2

theorem solution {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.PosDef) (a c : ι) :
    Integrable (fun x : ι → ℝ => x a * x c * Real.exp (-(1 / 2) * (x ⬝ᵥ (A *ᵥ x)))) ∧
    ∫ x : ι → ℝ, x a * x c * Real.exp (-(1 / 2) * (x ⬝ᵥ (A *ᵥ x))) =
      Real.sqrt ((2 * Real.pi) ^ Fintype.card ι / A.det) * A⁻¹ a c := by
  -- diagonalise: `A = U diag(l) Uᵀ`
  obtain ⟨U, l, hl, hU, hU', rfl⟩ := spectral_posDef A hA
  -- the integrand in the rotated coordinates `x = U y`
  have hcomp : (fun y : ι → ℝ => (U *ᵥ y) a * (U *ᵥ y) c *
      Real.exp (-(1 / 2) * ((U *ᵥ y) ⬝ᵥ ((U * Matrix.diagonal l * Uᵀ) *ᵥ (U *ᵥ y))))) =
      fun y : ι → ℝ => ∑ i, ∑ j, (U a i * U c j) *
        (y i * y j * Real.exp (-(1 / 2) * ∑ k, l k * y k ^ 2)) := by
    funext y
    have h1 : (U *ᵥ y) ⬝ᵥ ((U * Matrix.diagonal l * Uᵀ) *ᵥ (U *ᵥ y)) = ∑ i, l i * y i ^ 2 := by
      rw [quadForm_conj, Matrix.mulVec_mulVec, hU', Matrix.one_mulVec]
    rw [h1]
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hterm : ∀ i j, Integrable (fun y : ι → ℝ => (U a i * U c j) *
      (y i * y j * Real.exp (-(1 / 2) * ∑ k, l k * y k ^ 2))) := fun i j =>
    ((diag_moment l hl i j).1).const_mul _
  have hint : Integrable (fun y : ι → ℝ => ∑ i, ∑ j, (U a i * U c j) *
      (y i * y j * Real.exp (-(1 / 2) * ∑ k, l k * y k ^ 2))) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hterm i j
  refine ⟨(integrable_orth U hU hU' _).mp (hcomp ▸ hint), ?_⟩
  rw [← integral_orth U hU hU', hcomp,
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hterm i j)]
  -- only the diagonal terms `i = j` survive
  have hinner : ∀ i, ∫ y : ι → ℝ, ∑ j, (U a i * U c j) *
      (y i * y j * Real.exp (-(1 / 2) * ∑ k, l k * y k ^ 2)) =
      U a i * (l i)⁻¹ * U c i * ∏ k, Real.sqrt (2 * Real.pi / l k) := by
    intro i
    rw [integral_finsetSum _ (fun j _ => hterm i j)]
    simp_rw [integral_const_mul, (diag_moment l hl i _).2]
    simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  simp_rw [hinner]
  rw [det_conj U hU, inv_conj U hU hU' l (fun i => (hl i).ne'), ← prod_sqrt_const l hl,
    Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  ring
