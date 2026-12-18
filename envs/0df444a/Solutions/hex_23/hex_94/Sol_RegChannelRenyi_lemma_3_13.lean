-- Prove2me | solution 1 for RegChannelRenyi.lemma_3_13
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:28:59.779298+00:00
-- url     : https://prove2.me/submissions/5fb83fa5-3aa5-4477-a50d-3b0bbe310146

import Mathlib
import Definitions.hex_2c.hex_8d.Def_RegChannelRenyi_Variational
import Theorems.hex_e9.hex_67.Thm_ErlerGross_integral_cosh_div_cosh

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology MeasureTheory

noncomputable section

open RegChannelRenyi

namespace L313

/-! ### Part 1: the density `µ_s` -/

lemma cosh_lower (x : ℝ) : 1 + x ^ 2 / 4 ≤ Real.cosh x := by
  have key : ∀ y : ℝ, 0 ≤ y → 1 + y ^ 2 / 4 ≤ Real.cosh y := by
    intro y hy
    rw [Real.cosh_eq]
    have h1 := Real.quadratic_le_exp_of_nonneg hy
    have h2 := Real.add_one_le_exp (-y)
    nlinarith [sq_nonneg y]
  rcases le_total 0 x with h | h
  · exact key x h
  · have := key (-x) (by linarith)
    rwa [Real.cosh_neg, neg_sq] at this

lemma inv_cosh_bound (β t : ℝ) (hβ : 0 < β) :
    (Real.cosh (β * t))⁻¹ ≤ (max 1 (4 / β ^ 2)) * (1 + t ^ 2)⁻¹ := by
  have hc := cosh_lower (β * t)
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hcpos : 0 < Real.cosh (β * t) := Real.cosh_pos _
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hcpos hpos, one_mul]
  have hm1 : 1 ≤ max 1 (4 / β ^ 2) := le_max_left _ _
  have hm2 : 4 / β ^ 2 ≤ max 1 (4 / β ^ 2) := le_max_right _ _
  have hb2 : 0 < β ^ 2 := by positivity
  have h4 : 4 ≤ max 1 (4 / β ^ 2) * β ^ 2 := by
    have := mul_le_mul_of_nonneg_right hm2 hb2.le
    rwa [div_mul_cancel₀ _ hb2.ne'] at this
  nlinarith [sq_nonneg t, mul_pow β t 2]

lemma inv_cosh_measurable (β : ℝ) : Measurable (fun t : ℝ => (Real.cosh (β * t))⁻¹) := by
  fun_prop

lemma inv_cosh_integrable (β : ℝ) (hβ : 0 < β) :
    Integrable (fun t : ℝ => (Real.cosh (β * t))⁻¹) := by
  refine (integrable_inv_one_add_sq.const_mul (max 1 (4 / β ^ 2))).mono'
    (inv_cosh_measurable β).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun t => ?_
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.cosh_pos _))]
  exact inv_cosh_bound β t hβ

lemma cos_div_cosh_integrable (c β : ℝ) (hβ : 0 < β) :
    Integrable (fun t : ℝ => Real.cos (c * t) * (Real.cosh (β * t))⁻¹) := by
  have := (inv_cosh_integrable β hβ).bdd_mul (c := 1)
    (f := fun t => Real.cos (c * t)) (by fun_prop)
    (Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  exact this

lemma sin_div_cosh_integrable (c β : ℝ) (hβ : 0 < β) :
    Integrable (fun t : ℝ => Real.sin (c * t) * (Real.cosh (β * t))⁻¹) := by
  have := (inv_cosh_integrable β hβ).bdd_mul (c := 1)
    (f := fun t => Real.sin (c * t)) (by fun_prop)
    (Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
  exact this

/-- the half-line integral from the platform result `ErlerGross.integral_cosh_div_cosh` -/
lemma half_line (c β : ℝ) (hβ : 0 < β) :
    ∫ x in Set.Ioi (0 : ℝ), Real.cos (c * x) * (Real.cosh (β * x))⁻¹ =
      Real.pi / (2 * β) * (Real.cosh (Real.pi * c / (2 * β)))⁻¹ := by
  have h := (ErlerGross.integral_cosh_div_cosh ((c : ℂ) * Complex.I) (β : ℂ)
    (by simp [hβ])).2
  have hint : ∀ x : ℝ, Complex.cosh ((c : ℂ) * Complex.I * (x : ℂ)) / Complex.cosh ((β : ℂ) * (x : ℂ))
      = ((Real.cos (c * x) * (Real.cosh (β * x))⁻¹ : ℝ) : ℂ) := by
    intro x
    rw [show (c : ℂ) * Complex.I * (x : ℂ) = ((c * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.cosh_mul_I, show (β : ℂ) * (x : ℂ) = ((β * x : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cos, ← Complex.ofReal_cosh]
    push_cast
    ring
  simp_rw [hint] at h
  rw [integral_complex_ofReal] at h
  have hr : (Real.pi : ℂ) / (2 * (β : ℂ)) * (1 / Complex.cos ((Real.pi : ℂ) * ((c : ℂ) * Complex.I) /
      (2 * (β : ℂ)))) = ((Real.pi / (2 * β) * (Real.cosh (Real.pi * c / (2 * β)))⁻¹ : ℝ) : ℂ) := by
    rw [show (Real.pi : ℂ) * ((c : ℂ) * Complex.I) / (2 * (β : ℂ)) =
      ((Real.pi * c / (2 * β) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.cos_mul_I,
      ← Complex.ofReal_cosh]
    push_cast
    ring
  rw [hr] at h
  exact_mod_cast h

lemma full_line (c β : ℝ) (hβ : 0 < β) :
    ∫ x, Real.cos (c * x) * (Real.cosh (β * x))⁻¹ =
      Real.pi / β * (Real.cosh (Real.pi * c / (2 * β)))⁻¹ := by
  have h1 : (fun x : ℝ => Real.cos (c * x) * (Real.cosh (β * x))⁻¹) =
      fun x => (fun y : ℝ => Real.cos (c * y) * (Real.cosh (β * y))⁻¹) |x| := by
    funext x
    simp only
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx, mul_neg, mul_neg, Real.cos_neg, Real.cosh_neg]
  rw [h1, integral_comp_abs (f := fun y : ℝ => Real.cos (c * y) * (Real.cosh (β * y))⁻¹),
    half_line c β hβ]
  field_simp

lemma sin_line (c β : ℝ) : ∫ x, Real.sin (c * x) * (Real.cosh (β * x))⁻¹ = 0 := by
  have hodd : ∀ t, Real.sin (c * -t) * (Real.cosh (β * -t))⁻¹ =
      -(Real.sin (c * t) * (Real.cosh (β * t))⁻¹) := by
    intro t
    rw [show c * -t = -(c * t) by ring, show β * -t = -(β * t) by ring, Real.sin_neg,
      Real.cosh_neg]
    ring
  have h := integral_neg_eq_self (fun t => Real.sin (c * t) * (Real.cosh (β * t))⁻¹) volume
  simp only [hodd, integral_neg] at h
  linarith

lemma mu_eq (s t : ℝ) : muDensity s t = (2 / s) * (Real.cosh ((2 * Real.pi / s) * t))⁻¹ := by
  unfold muDensity
  rw [show 2 * Real.pi * t / s = (2 * Real.pi / s) * t by ring]
  field_simp

lemma mu_measurable (s : ℝ) : Measurable (muDensity s) := by
  unfold muDensity
  fun_prop

lemma mu_integrable (s : ℝ) (hs : 0 < s) : Integrable (muDensity s) := by
  have : muDensity s = fun t => (2 / s) * (Real.cosh ((2 * Real.pi / s) * t))⁻¹ := by
    funext t; exact mu_eq s t
  rw [this]
  exact (inv_cosh_integrable _ (by positivity)).const_mul _

lemma mu_cos_integrable (s : ℝ) (hs : 0 < s) (b : ℝ) :
    Integrable (fun t => muDensity s t * Real.cos (b * t)) := by
  have : (fun t => muDensity s t * Real.cos (b * t)) =
      fun t => (2 / s) * (Real.cos (b * t) * (Real.cosh ((2 * Real.pi / s) * t))⁻¹) := by
    funext t; rw [mu_eq]; ring
  rw [this]
  exact (cos_div_cosh_integrable _ _ (by positivity)).const_mul _

lemma mu_sin_integrable (s : ℝ) (hs : 0 < s) (b : ℝ) :
    Integrable (fun t => muDensity s t * Real.sin (b * t)) := by
  have : (fun t => muDensity s t * Real.sin (b * t)) =
      fun t => (2 / s) * (Real.sin (b * t) * (Real.cosh ((2 * Real.pi / s) * t))⁻¹) := by
    funext t; rw [mu_eq]; ring
  rw [this]
  exact (sin_div_cosh_integrable _ _ (by positivity)).const_mul _

lemma mu_cos_integral (s : ℝ) (hs : 0 < s) (b : ℝ) :
    ∫ t, muDensity s t * Real.cos (b * t) = (Real.cosh (s * b / 4))⁻¹ := by
  have : (fun t => muDensity s t * Real.cos (b * t)) =
      fun t => (2 / s) * (Real.cos (b * t) * (Real.cosh ((2 * Real.pi / s) * t))⁻¹) := by
    funext t; rw [mu_eq]; ring
  rw [this, integral_const_mul, full_line b _ (by positivity)]
  have hpi := Real.pi_pos
  rw [show Real.pi * b / (2 * (2 * Real.pi / s)) = s * b / 4 by field_simp; ring]
  field_simp

lemma mu_sin_integral (s : ℝ) (b : ℝ) :
    ∫ t, muDensity s t * Real.sin (b * t) = 0 := by
  have : (fun t => muDensity s t * Real.sin (b * t)) =
      fun t => (2 / s) * (Real.sin (b * t) * (Real.cosh ((2 * Real.pi / s) * t))⁻¹) := by
    funext t; rw [mu_eq]; ring
  rw [this, integral_const_mul, sin_line, mul_zero]

lemma mu_isProbDensity (s : ℝ) (hs : 0 < s) : IsProbDensity (muDensity s) := by
  refine ⟨mu_measurable s, fun t => ?_, mu_integrable s hs, ?_⟩
  · unfold muDensity
    have := Real.cosh_pos (2 * Real.pi * t / s)
    positivity
  · have h := mu_cos_integral s hs 0
    simp only [zero_mul, Real.cos_zero, mul_one, mul_zero, zero_div, Real.cosh_zero,
      inv_one] at h
    exact h

/-! ### Part 2: matrix tools -/

section Tools

variable {n : Type} [Fintype n] [DecidableEq n]

lemma psd_sum {κ : Type} [Fintype κ] (F : κ → Matrix n n ℂ) (hF : ∀ k, (F k).PosSemidef) :
    (∑ k, F k).PosSemidef := by
  classical
  refine Finset.sum_induction F (fun M => M.PosSemidef) (fun _ _ ha hb => ha.add hb)
    PosSemidef.zero (fun k _ => hF k)

/-- Kraus form of the adjoint of `I_R ⊗ E` for a CPTP map `E` -/
lemma kraus_of_cptp {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (r : Type) [Fintype r] [DecidableEq r] (E : MatrixMap a b ℂ) (hE : IsCPTP E) :
    ∃ K : ((r × b) × (r × a)) → Matrix (r × b) (r × a) ℂ,
      (∀ Y, adjointMap (idTensor r E) Y = ∑ k, (K k)ᴴ * Y * K k) ∧ ∑ k, (K k)ᴴ * K k = 1 := by
  have hCP : (idTensor r E).IsCompletelyPositive :=
    MatrixMap.IsCompletelyPositive.kron MatrixMap.IsCompletelyPositive.id hE.1
  have hTP : (idTensor r E).IsTracePreserving :=
    MatrixMap.IsTracePreserving.kron MatrixMap.IsTracePreserving.id hE.2
  obtain ⟨K, hK⟩ := MatrixMap.IsCompletelyPositive.exists_kraus _ hCP
  have hap : ∀ X, idTensor r E X = ∑ k, K k * X * (K k)ᴴ := by
    intro X
    rw [hK]
    unfold MatrixMap.of_kraus
    rw [LinearMap.sum_apply]
    rfl
  refine ⟨K, fun Y => ?_, ?_⟩
  · ext i j
    simp only [adjointMap, Matrix.of_apply, hap, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.single_apply]
    simp only [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      ite_mul, zero_mul, Finset.sum_const_zero, star_sum, star_mul', star_star, Finset.sum_mul,
      apply_ite (star : ℂ → ℂ), star_one, star_zero, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_irrel]
    conv_lhs => enter [2, x]; rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => enter [2, c]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun z _ => ?_
    ring
  · ext i j
    have h := hTP (Matrix.single j i (1 : ℂ))
    rw [hap] at h
    simp only [Matrix.trace, Matrix.diag, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, ite_mul, zero_mul, Finset.sum_const_zero,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, one_mul] at h
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
    rw [← h, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun c _ => ?_
    ring

end Tools

section Tools2

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

lemma kraus_psd {κ : Type} [Fintype κ] (K : κ → Matrix m n ℂ) (Y : Matrix m m ℂ)
    (hY : Y.PosSemidef) : (∑ k, (K k)ᴴ * Y * K k).PosSemidef :=
  psd_sum _ fun k => hY.conjTranspose_mul_mul_same (K k)

lemma kraus_posDef {κ : Type} [Fintype κ] (K : κ → Matrix m n ℂ) (hK : ∑ k, (K k)ᴴ * K k = 1)
    (Y : Matrix m m ℂ) (hY : Y.PosDef) : (∑ k, (K k)ᴴ * Y * K k).PosDef := by
  have hH : (∑ k, (K k)ᴴ * Y * K k).IsHermitian := (kraus_psd K Y hY.posSemidef).1
  refine PosDef.of_dotProduct_mulVec_pos hH fun x hx => ?_
  have h1 : star x ⬝ᵥ (∑ k, (K k)ᴴ * Y * K k) *ᵥ x =
      ∑ k, star (K k *ᵥ x) ⬝ᵥ Y *ᵥ (K k *ᵥ x) := by
    rw [Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec]
  have h2 : ∃ k, K k *ᵥ x ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hx
    have e : x = (∑ k, (K k)ᴴ * K k) *ᵥ x := by rw [hK, one_mulVec]
    rw [e, Matrix.sum_mulVec]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← mulVec_mulVec, hall k, mulVec_zero]
  obtain ⟨k0, hk0⟩ := h2
  rw [h1]
  exact Finset.sum_pos' (fun k _ => hY.posSemidef.dotProduct_mulVec_nonneg _)
    ⟨k0, Finset.mem_univ _, hY.dotProduct_mulVec_pos hk0⟩

/-- Kadison–Schwarz inequality for a unital map in Kraus form -/
lemma kadison {κ : Type} [Fintype κ] (K : κ → Matrix m n ℂ) (hK : ∑ k, (K k)ᴴ * K k = 1)
    (X : Matrix m m ℂ) (hX : X.IsHermitian) :
    ((∑ k, (K k)ᴴ * (X * X) * K k) -
      (∑ k, (K k)ᴴ * X * K k) * (∑ k, (K k)ᴴ * X * K k)).PosSemidef := by
  set Φ := ∑ k, (K k)ᴴ * X * K k with hΦdef
  have hΦ : Φᴴ = Φ := by
    rw [hΦdef, conjTranspose_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hX.eq]
    simp only [Matrix.mul_assoc]
  have expand : ∀ k, (X * K k - K k * Φ)ᴴ * (X * K k - K k * Φ) =
      (K k)ᴴ * (X * X) * K k - (K k)ᴴ * X * K k * Φ - Φ * ((K k)ᴴ * X * K k) +
        Φ * ((K k)ᴴ * K k) * Φ := by
    intro k
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hX.eq, hΦ]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  have hsum : (∑ k, (K k)ᴴ * (X * X) * K k) - Φ * Φ =
      ∑ k, (X * K k - K k * Φ)ᴴ * (X * K k - K k * Φ) := by
    simp only [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, hK, mul_one, ← hΦdef]
    noncomm_ring
  rw [hsum]
  exact psd_sum _ fun k => posSemidef_conjTranspose_mul_self _

end Tools2

section Tools3

variable {n : Type} [Fintype n] [DecidableEq n]

/-- operator monotonicity of the square root, in the form needed: `X² ≤ S²`, `X, S ≥ 0` ⟹ `X ≤ S` -/
lemma le_of_sq_le (X S : Matrix n n ℂ) (hX : X.PosSemidef) (hS : S.PosSemidef)
    (h : (S * S - X * X).PosSemidef) : (S - X).PosSemidef := by
  have hD : (S - X).IsHermitian := hS.1.sub hX.1
  rw [hD.posSemidef_iff_eigenvalues_nonneg]
  intro i
  simp only [Pi.zero_apply]
  by_contra hneg
  push_neg at hneg
  set μ := hD.eigenvalues i with hμ
  set u : n → ℂ := ⇑(hD.eigenvectorBasis i) with hu_def
  have hu : (S - X) *ᵥ u = μ • u := hD.mulVec_eigenvectorBasis i
  have hu' : (S - X) *ᵥ u = (μ : ℂ) • u := by
    rw [hu]
    ext j
    simp [Complex.real_smul]
  have hu0 : u ≠ 0 := by
    intro h0
    have hne := hD.eigenvectorBasis.orthonormal.ne_zero i
    apply hne
    ext j
    exact congrFun h0 j
  have hq := Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg u)
  have ha := Complex.nonneg_iff.mp (hS.dotProduct_mulVec_nonneg u)
  have hb := Complex.nonneg_iff.mp (hX.dotProduct_mulVec_nonneg u)
  have e : S * S - X * X = S * (S - X) + (S - X) * X := by noncomm_ring
  have herm : star u ⬝ᵥ (S - X) *ᵥ (X *ᵥ u) = star ((S - X) *ᵥ u) ⬝ᵥ (X *ᵥ u) := by
    rw [dotProduct_mulVec, star_mulVec, hD.eq]
  have hval : star u ⬝ᵥ (S * S - X * X) *ᵥ u =
      (μ : ℂ) * (star u ⬝ᵥ S *ᵥ u) + (μ : ℂ) * (star u ⬝ᵥ X *ᵥ u) := by
    rw [e, add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, hu', herm, hu',
      mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      Complex.star_def, Complex.conj_ofReal]
  have hq1 := hq.1
  rw [hval] at hq1
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero] at hq1
  have hsum0 : (star u ⬝ᵥ S *ᵥ u).re + (star u ⬝ᵥ X *ᵥ u).re = 0 := by
    nlinarith [ha.1, hb.1]
  have ha0 : star u ⬝ᵥ S *ᵥ u = 0 := Complex.ext (by simp; linarith [ha.1, hb.1])
    (by simp; linarith [ha.2])
  have hb0 : star u ⬝ᵥ X *ᵥ u = 0 := Complex.ext (by simp; linarith [ha.1, hb.1])
    (by simp; linarith [hb.2])
  have hSu := (hS.dotProduct_mulVec_zero_iff u).mp ha0
  have hXu := (hX.dotProduct_mulVec_zero_iff u).mp hb0
  have h0 : (S - X) *ᵥ u = 0 := by rw [sub_mulVec, hSu, hXu, sub_zero]
  rw [hu] at h0
  rcases smul_eq_zero.mp h0 with h1 | h1
  · linarith
  · exact hu0 h1

/-- the Cauchy-matrix Schur multiplier `Z ↦ [Z_ij / (α_i + α_j)]` preserves positivity -/
lemma cauchy_psd (Z : Matrix n n ℂ) (hZ : Z.PosSemidef) (α : n → ℝ) (hα : ∀ i, 0 < α i) :
    (Matrix.of fun i j => Z i j * (((α i + α j)⁻¹ : ℝ) : ℂ)).PosSemidef := by
  set C := Matrix.of fun i j => Z i j * (((α i + α j)⁻¹ : ℝ) : ℂ) with hC
  have hCH : C.IsHermitian := by
    ext i j
    simp only [hC, conjTranspose_apply, of_apply, star_mul', Complex.star_def,
      Complex.conj_ofReal]
    rw [← Complex.star_def, hZ.1.apply i j, add_comm (α j)]
  refine PosSemidef.of_dotProduct_mulVec_nonneg hCH fun x => ?_
  have him : (star x ⬝ᵥ C *ᵥ x).im = 0 := hCH.im_star_dotProduct_mulVec_self x
  refine Complex.nonneg_iff.mpr ⟨?_, by rw [him]⟩
  set c : n → n → ℝ := fun i j => (star (x i) * Z i j * x j).re with hc
  have hv : (star x ⬝ᵥ C *ᵥ x).re = ∑ i, ∑ j, c i j * (α i + α j)⁻¹ := by
    simp only [dotProduct, mulVec, hC, of_apply, Complex.re_sum, Finset.mul_sum, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show star (x i) * (Z i j * (((α i + α j)⁻¹ : ℝ) : ℂ) * x j) =
      (((α i + α j)⁻¹ : ℝ) : ℂ) * (star (x i) * Z i j * x j) by ring, Complex.re_ofReal_mul,
      mul_comm]
  have hint : ∀ i j, IntegrableOn (fun t => Real.exp (-(α i + α j) * t)) (Set.Ioi 0) :=
    fun i j => exp_neg_integrableOn_Ioi 0 (by linarith [hα i, hα j])
  have hexp : ∀ i j, (α i + α j)⁻¹ = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(α i + α j) * t) := by
    intro i j
    rw [integral_exp_mul_Ioi (by linarith [hα i, hα j] : -(α i + α j) < 0) 0]
    simp only [mul_zero, Real.exp_zero]
    rw [neg_div, div_neg, neg_neg, one_div]
  have hstep : ∑ i, ∑ j, c i j * (α i + α j)⁻¹ =
      ∫ t in Set.Ioi (0 : ℝ), ∑ i, ∑ j, c i j * Real.exp (-(α i + α j) * t) := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (hint i j).const_mul _))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => (hint i j).const_mul _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, hexp]
  rw [hv, hstep]
  refine setIntegral_nonneg measurableSet_Ioi fun t _ => ?_
  have hy := Complex.nonneg_iff.mp
    (hZ.dotProduct_mulVec_nonneg (fun j => (Real.exp (-(α j) * t) : ℂ) * x j))
  convert hy.1 using 1
  simp only [dotProduct, mulVec, Complex.re_sum, Pi.star_apply, Finset.mul_sum, hc]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show star ((Real.exp (-(α i) * t) : ℂ) * x i) * (Z i j * ((Real.exp (-(α j) * t) : ℂ) * x j)) =
    ((Real.exp (-(α i + α j) * t) : ℝ) : ℂ) * (star (x i) * Z i j * x j) by
      rw [star_mul', Complex.star_def, Complex.conj_ofReal,
        show -(α i + α j) * t = -(α i) * t + -(α j) * t by ring, Real.exp_add]
      push_cast
      ring, Complex.re_ofReal_mul, mul_comm]

end Tools3

section Core

variable {n : Type} [Fintype n] [DecidableEq n]

/-- diagonal matrix of real powers -/
def Dp (a : n → ℝ) (p : ℝ) : Matrix n n ℂ := diagonal fun i => ((a i ^ p : ℝ) : ℂ)

lemma Dp_conj (a : n → ℝ) (p : ℝ) : (Dp a p)ᴴ = Dp a p := by
  simp [Dp, diagonal_conjTranspose, Pi.star_def, Complex.star_def, Complex.conj_ofReal]

lemma diagXdiag (d e : n → ℂ) (X : Matrix n n ℂ) (i j : n) :
    (diagonal d * X * diagonal e) i j = d i * X i j * e j := by
  simp [diagonal_mul, mul_diagonal]

lemma DXD_apply (a : n → ℝ) (p q : ℝ) (X : Matrix n n ℂ) (i j : n) :
    (Dp a p * X * Dp a q) i j = ((a i ^ p : ℝ) : ℂ) * X i j * ((a j ^ q : ℝ) : ℂ) := by
  simp [Dp, diagonal_mul, mul_diagonal]

lemma scal (ai aj s : ℝ) (hi : 0 < ai) (hj : 0 < aj) :
    (1 / 2) * (ai ^ (-s / 2) * aj ^ (-s / 2)) *
        (Real.cosh (s * (Real.log ai - Real.log aj) / 4))⁻¹ =
      ai ^ (-s / 4) * aj ^ (-s / 4) * (ai ^ (s / 2) + aj ^ (s / 2))⁻¹ := by
  rw [Real.rpow_def_of_pos hi, Real.rpow_def_of_pos hj, Real.rpow_def_of_pos hi,
    Real.rpow_def_of_pos hj, Real.rpow_def_of_pos hi, Real.rpow_def_of_pos hj, Real.cosh_eq]
  set x := Real.log ai
  set y := Real.log aj
  set u := Real.exp (x * (s / 4)) with hu
  set v := Real.exp (y * (s / 4)) with hv
  have hu0 : 0 < u := Real.exp_pos _
  have hv0 : 0 < v := Real.exp_pos _
  have e1 : Real.exp (x * (-s / 2)) = (u ^ 2)⁻¹ := by
    rw [hu, ← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
  have e2 : Real.exp (y * (-s / 2)) = (v ^ 2)⁻¹ := by
    rw [hv, ← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
  have e3 : Real.exp (x * (-s / 4)) = u⁻¹ := by
    rw [hu, ← Real.exp_neg]; congr 1; ring
  have e4 : Real.exp (y * (-s / 4)) = v⁻¹ := by
    rw [hv, ← Real.exp_neg]; congr 1; ring
  have e5 : Real.exp (x * (s / 2)) = u ^ 2 := by
    rw [hu, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e6 : Real.exp (y * (s / 2)) = v ^ 2 := by
    rw [hv, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e7 : Real.exp (s * (x - y) / 4) = u * v⁻¹ := by
    rw [hu, hv, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  have e8 : Real.exp (-(s * (x - y) / 4)) = v * u⁻¹ := by
    rw [hu, hv, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  field_simp

end Core

section Core2

variable {n : Type} [Fintype n] [DecidableEq n]

lemma core (W : Matrix n n ℂ) (hW : star W * W = 1) (hW' : W * star W = 1)
    (a : n → ℝ) (ha : ∀ i, 0 < a i) (s : ℝ) (c₁ li : ℝ) (hc₁ : 0 ≤ c₁) (hc : c₁ * c₁ = li)
    (Kmat S M Ival : Matrix n n ℂ) (hSpsd : S.PosSemidef) (hSM : S * S = M)
    (hKS : (S - Kmat).PosSemidef)
    (hIval : ∀ i j, (star W * Ival * W) i j =
      ((1 : Matrix n n ℂ) - (li : ℂ) • (Dp a (-s / 2) * (star W * M * W) * Dp a (-s / 2))) i j *
        (((Real.cosh (s * (Real.log (a i) - Real.log (a j)) / 4))⁻¹ : ℝ) : ℂ)) :
    ((1 - (c₁ : ℂ) • ((W * Dp a (-s / 4) * star W) * Kmat * (W * Dp a (-s / 4) * star W))) -
      (1 / 2 : ℂ) • Ival).PosSemidef := by
  have hW2 : ∀ X : Matrix n n ℂ, star W * (W * X) = X := by
    intro X; rw [← Matrix.mul_assoc, hW, Matrix.one_mul]
  have hW3 : ∀ X : Matrix n n ℂ, W * (star W * X) = X := by
    intro X; rw [← Matrix.mul_assoc, hW', Matrix.one_mul]
  set α : n → ℝ := fun i => a i ^ (s / 2) with hα
  have hαpos : ∀ i, 0 < α i := fun i => Real.rpow_pos_of_pos (ha i) _
  set S' := star W * S * W with hS'
  set K' := star W * Kmat * W with hK'
  set M' := star W * M * W with hM'
  set G : Matrix n n ℂ := (c₁ : ℂ) • S' with hG
  set Dα : Matrix n n ℂ := diagonal fun i => ((α i : ℝ) : ℂ) with hDα
  set Z := (Dα - G)ᴴ * (Dα - G) with hZ
  set Q := (Matrix.of fun i j => Z i j * (((α i + α j)⁻¹ : ℝ) : ℂ)) + (c₁ : ℂ) • (S' - K')
    with hQdef
  have hQ : Q.PosSemidef := by
    refine (cauchy_psd Z (posSemidef_conjTranspose_mul_self _) α hαpos).add ?_
    have h1 : (S' - K').PosSemidef := by
      have := hKS.conjTranspose_mul_mul_same W
      rw [← star_eq_conjTranspose, Matrix.mul_sub, Matrix.sub_mul] at this
      exact this
    exact h1.smul (by exact_mod_cast hc₁)
  have hSH : S'ᴴ = S' := by
    rw [hS', conjTranspose_mul, conjTranspose_mul, hSpsd.1.eq, star_eq_conjTranspose,
      conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hGH : Gᴴ = G := by
    rw [hG, conjTranspose_smul, hSH, Complex.star_def, Complex.conj_ofReal]
  have hDαH : Dαᴴ = Dα := by
    simp [hDα, diagonal_conjTranspose, Pi.star_def, Complex.star_def, Complex.conj_ofReal]
  have hSS : S' * S' = M' := by
    rw [hS', hM', ← hSM]
    simp only [Matrix.mul_assoc, hW2, hW3]
  have hZe : Z = Dα * Dα - Dα * G - G * Dα + (c₁ * c₁ : ℂ) • M' := by
    rw [hZ, conjTranspose_sub, hDαH, hGH, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hG]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hSS]
    abel
  -- the target in the eigenbasis
  have hΦP : star W * ((1 - (c₁ : ℂ) • ((W * Dp a (-s / 4) * star W) * Kmat *
      (W * Dp a (-s / 4) * star W))) - (1 / 2 : ℂ) • Ival) * W =
      Dp a (-s / 4) * Q * Dp a (-s / 4) := by
    ext i j
    have e1 : star W * ((1 - (c₁ : ℂ) • ((W * Dp a (-s / 4) * star W) * Kmat *
        (W * Dp a (-s / 4) * star W))) - (1 / 2 : ℂ) • Ival) * W =
        1 - (c₁ : ℂ) • (Dp a (-s / 4) * K' * Dp a (-s / 4)) - (1 / 2 : ℂ) • (star W * Ival * W) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        hW, hK']
      congr 2
      simp only [Matrix.mul_assoc, hW2, hW, Matrix.mul_one]
    rw [e1]
    have hinv : (((α i + α j)⁻¹ : ℝ) : ℂ) * (((α i : ℝ) : ℂ) + ((α j : ℝ) : ℂ)) = 1 := by
      rw [← Complex.ofReal_add, ← Complex.ofReal_mul,
        inv_mul_cancel₀ (ne_of_gt (add_pos (hαpos i) (hαpos j))), Complex.ofReal_one]
    have hcC : (c₁ : ℂ) * (c₁ : ℂ) = (li : ℂ) := by exact_mod_cast hc
    have hsc : (1 / 2 : ℂ) * (((a i ^ (-s / 2) : ℝ) : ℂ) * ((a j ^ (-s / 2) : ℝ) : ℂ)) *
        (((Real.cosh (s * (Real.log (a i) - Real.log (a j)) / 4))⁻¹ : ℝ) : ℂ) =
        ((a i ^ (-s / 4) : ℝ) : ℂ) * ((a j ^ (-s / 4) : ℝ) : ℂ) * (((α i + α j)⁻¹ : ℝ) : ℂ) := by
      have h := scal (a i) (a j) s (ha i) (ha j)
      have h' : ((1 / 2 * (a i ^ (-s / 2) * a j ^ (-s / 2)) *
          (Real.cosh (s * (Real.log (a i) - Real.log (a j)) / 4))⁻¹ : ℝ) : ℂ) =
          ((a i ^ (-s / 4) * a j ^ (-s / 4) * (α i + α j)⁻¹ : ℝ) : ℂ) := by rw [h]
      simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_ofNat] at h'
      exact h'
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, DXD_apply, hIval, hQdef,
        Matrix.add_apply, Matrix.of_apply, hZe, hDα, hG, diagonal_mul_diagonal, diagonal_mul,
        mul_diagonal, diagonal_apply_eq, Matrix.one_apply_eq]
      have F1 : (((Real.cosh (s * (Real.log (a i) - Real.log (a i)) / 4))⁻¹ : ℝ) : ℂ) = 1 := by
        simp
      have F3 : ((a i ^ (-s / 4) : ℝ) : ℂ) * ((a i ^ (-s / 4) : ℝ) : ℂ) * ((α i : ℝ) : ℂ) = 1 := by
        have h : a i ^ (-s / 4) * a i ^ (-s / 4) * α i = 1 := by
          simp only [hα]
          rw [← Real.rpow_add (ha i), ← Real.rpow_add (ha i),
            show -s / 4 + -s / 4 + s / 2 = 0 by ring, Real.rpow_zero]
        have h' := congrArg (fun x : ℝ => (x : ℂ)) h
        simp only [Complex.ofReal_mul, Complex.ofReal_one] at h'
        exact h'
      have F2 : (((α i + α i)⁻¹ : ℝ) : ℂ) * ((α i : ℝ) : ℂ) = 1 / 2 := by
        have h : (α i + α i)⁻¹ * α i = 1 / 2 := by
          have := hαpos i
          field_simp
          ring
        have h' := congrArg (fun x : ℝ => (x : ℂ)) h
        simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
          Complex.ofReal_ofNat] at h'
        exact h'
      linear_combination (-1 / 2 : ℂ) * F1 +
        (2 * ((a i ^ (-s / 4) : ℝ) : ℂ) * ((a i ^ (-s / 4) : ℝ) : ℂ) * (c₁ : ℂ) * S' i i -
          ((a i ^ (-s / 4) : ℝ) : ℂ) * ((a i ^ (-s / 4) : ℝ) : ℂ) * ((α i : ℝ) : ℂ)) * F2 +
        (-1 / 2 : ℂ) * F3 + ((li : ℂ) * M' i i) * hsc -
        (M' i i * ((a i ^ (-s / 4) : ℝ) : ℂ) * ((a i ^ (-s / 4) : ℝ) : ℂ) *
          (((α i + α i)⁻¹ : ℝ) : ℂ)) * hcC
    · simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, DXD_apply, hIval, hQdef,
        Matrix.add_apply, Matrix.of_apply, hZe, hDα, hG, diagonal_mul_diagonal, diagonal_mul,
        mul_diagonal, diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
      linear_combination (((a i ^ (-s / 4) : ℝ) : ℂ) * ((a j ^ (-s / 4) : ℝ) : ℂ) * (c₁ : ℂ) *
          S' i j) * hinv -
        (M' i j * ((a i ^ (-s / 4) : ℝ) : ℂ) * ((a j ^ (-s / 4) : ℝ) : ℂ) *
          (((α i + α j)⁻¹ : ℝ) : ℂ)) * hcC + ((li : ℂ) * M' i j) * hsc
  have hP : ((1 - (c₁ : ℂ) • ((W * Dp a (-s / 4) * star W) * Kmat * (W * Dp a (-s / 4) * star W))) -
      (1 / 2 : ℂ) • Ival) = (Dp a (-s / 4) * star W)ᴴ * Q * (Dp a (-s / 4) * star W) := by
    rw [conjTranspose_mul, Dp_conj, star_eq_conjTranspose, conjTranspose_conjTranspose,
      ← star_eq_conjTranspose]
    rw [show W * Dp a (-s / 4) * Q * (Dp a (-s / 4) * star W) =
      W * (Dp a (-s / 4) * Q * Dp a (-s / 4)) * star W by simp only [Matrix.mul_assoc], ← hΦP]
    simp only [Matrix.mul_assoc, hW', Matrix.mul_one, hW3]
  rw [hP]
  exact hQ.conjTranspose_mul_mul_same _

end Core2

section Integrals

variable {n : Type} [Fintype n] [DecidableEq n]

lemma mu_exp_eq (s c : ℂ) (μt b t : ℝ) :
    ((μt : ℝ) : ℂ) * c * Complex.exp (((b * t : ℝ) : ℂ) * Complex.I) =
      c * (((μt * Real.cos (b * t) : ℝ) : ℂ) + ((μt * Real.sin (b * t) : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring

lemma mu_exp_integrable (s : ℝ) (hs : 0 < s) (c : ℂ) (b : ℝ) :
    Integrable (fun t : ℝ => ((muDensity s t : ℝ) : ℂ) * c *
      Complex.exp (((b * t : ℝ) : ℂ) * Complex.I)) := by
  have h : (fun t : ℝ => ((muDensity s t : ℝ) : ℂ) * c *
      Complex.exp (((b * t : ℝ) : ℂ) * Complex.I)) = fun t => c *
      (((muDensity s t * Real.cos (b * t) : ℝ) : ℂ) +
        ((muDensity s t * Real.sin (b * t) : ℝ) : ℂ) * Complex.I) := by
    funext t; exact mu_exp_eq 0 c _ b t
  rw [h]
  refine Integrable.const_mul ?_ c
  exact (mu_cos_integrable s hs b).ofReal.add ((mu_sin_integrable s hs b).ofReal.mul_const _)

lemma mu_exp_integral (s : ℝ) (hs : 0 < s) (c : ℂ) (b : ℝ) :
    ∫ t : ℝ, ((muDensity s t : ℝ) : ℂ) * c * Complex.exp (((b * t : ℝ) : ℂ) * Complex.I) =
      c * (((Real.cosh (s * b / 4))⁻¹ : ℝ) : ℂ) := by
  have h : (fun t : ℝ => ((muDensity s t : ℝ) : ℂ) * c *
      Complex.exp (((b * t : ℝ) : ℂ) * Complex.I)) = fun t => c *
      (((muDensity s t * Real.cos (b * t) : ℝ) : ℂ) +
        ((muDensity s t * Real.sin (b * t) : ℝ) : ℂ) * Complex.I) := by
    funext t; exact mu_exp_eq 0 c _ b t
  rw [h, integral_const_mul, integral_add (mu_cos_integrable s hs b).ofReal
    ((mu_sin_integrable s hs b).ofReal.mul_const _), integral_mul_const,
    integral_complex_ofReal, integral_complex_ofReal, mu_cos_integral s hs b, mu_sin_integral]
  simp

lemma phi_integral (f : ℝ → Matrix n n ℂ) (hf : MatIntegrable f) (W : Matrix n n ℂ) (i j : n) :
    (star W * matIntegral f * W) i j = ∫ t, (star W * f t * W) i j := by
  simp only [Matrix.mul_apply, matIntegral, Matrix.of_apply]
  rw [integral_finsetSum _ (fun y _ => (integrable_finsetSum _ (fun x _ =>
    ((hf x y).const_mul _))).mul_const _)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_mul_const, integral_finsetSum _ (fun x _ => (hf x y).const_mul _)]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_const_mul]

end Integrals

section CfcFacts

variable {n : Type} [Fintype n] [DecidableEq n]

lemma cfc_eigen (X : Matrix n n ℂ) (hX : X.IsHermitian) (g : ℝ → ℝ) :
    cfc g X = (hX.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun i => ((g (hX.eigenvalues i) : ℝ) : ℂ)) *
        star (hX.eigenvectorUnitary : Matrix n n ℂ) := by
  rw [hX.cfc_eq g, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rfl

lemma cfc_psd (X : Matrix n n ℂ) (hX : X.IsHermitian) (g : ℝ → ℝ)
    (hg : ∀ i, 0 ≤ g (hX.eigenvalues i)) : (cfc g X).PosSemidef := by
  rw [cfc_eigen X hX g]
  have hD : (diagonal (fun i => ((g (hX.eigenvalues i) : ℝ) : ℂ))).PosSemidef := by
    refine PosSemidef.diagonal (fun i => ?_)
    simp only [Pi.zero_apply]
    exact_mod_cast hg i
  have := hD.conjTranspose_mul_mul_same (star (hX.eigenvectorUnitary : Matrix n n ℂ))
  rwa [star_eq_conjTranspose, conjTranspose_conjTranspose] at this

lemma spec_nonneg (X : Matrix n n ℂ) (hX : X.PosSemidef) (x : ℝ) (hx : x ∈ spectrum ℝ X) :
    0 ≤ x := by
  rw [hX.1.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  exact hX.eigenvalues_nonneg i

lemma spec_pos (X : Matrix n n ℂ) (hX : X.PosDef) (x : ℝ) (hx : x ∈ spectrum ℝ X) :
    0 < x := by
  rw [hX.1.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  exact hX.eigenvalues_pos i

lemma msqrt_psd (X : Matrix n n ℂ) (hX : X.PosSemidef) : (msqrt X).PosSemidef :=
  cfc_psd X hX.1 _ fun i => Real.sqrt_nonneg _

lemma msqrt_sq (X : Matrix n n ℂ) (hX : X.PosSemidef) : msqrt X * msqrt X = X := by
  unfold msqrt
  rw [← cfc_mul Real.sqrt Real.sqrt X]
  conv_rhs => rw [← cfc_id' ℝ X (ha := hX.1)]
  apply cfc_congr
  intro x hx
  exact Real.mul_self_sqrt (spec_nonneg X hX x hx)

lemma mpow_psd (X : Matrix n n ℂ) (hX : X.PosDef) (p : ℝ) : (mpow X p).PosSemidef :=
  cfc_psd X hX.1 _ fun i => Real.rpow_nonneg (hX.eigenvalues_pos i).le _

lemma mpow_half_sq (X : Matrix n n ℂ) (hX : X.PosDef) (s : ℝ) :
    mpow X (s / 2) * mpow X (s / 2) = mpow X s := by
  unfold mpow
  rw [← cfc_mul (fun x : ℝ => x ^ (s / 2)) (fun x : ℝ => x ^ (s / 2)) X]
  apply cfc_congr
  intro x hx
  simp only
  rw [← Real.rpow_add (spec_pos X hX x hx)]
  congr 1
  ring

end CfcFacts

end L313

theorem solution {a b r : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype r] [DecidableEq r] (E F : MatrixMap a b ℂ) (hE : IsCPTP E) (hF : IsCPTP F)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (T : Matrix (r × b) (r × b) ℂ) (hT : T.PosDef)
    (lam : ℝ) (hlam : lamMax (Nop E F s T) ≤ (lam : EReal)) :
    let A := adjointMap (idTensor r F) T
    let H := 1 - ((lam⁻¹ : ℝ) : ℂ) • Nop E F s T
    let f : ℝ → Matrix (r × a) (r × a) ℂ :=
      fun t => ((muDensity s t : ℝ) : ℂ) • (expIt t (mlog A) * H * expIt (-t) (mlog A))
    MatIntegrable f ∧
      ((1 - ((lam ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) • Nop E F (s / 2) T) -
        ((1 / 2 : ℂ) • matIntegral f)).PosSemidef ∧
      IsProbDensity (muDensity s) := by
  intro A H f
  obtain ⟨KE, hKE, hKE1⟩ := L313.kraus_of_cptp r E hE
  obtain ⟨KF, hKF, hKF1⟩ := L313.kraus_of_cptp r F hF
  have hApd : A.PosDef := by
    show (adjointMap (idTensor r F) T).PosDef
    rw [hKF T]
    exact L313.kraus_posDef KF hKF1 T hT
  have hAH : A.IsHermitian := hApd.isHermitian
  set W := (hAH.eigenvectorUnitary : Matrix (r × a) (r × a) ℂ) with hWdef
  set ev := hAH.eigenvalues with hev
  have hev_pos : ∀ i, 0 < ev i := hApd.eigenvalues_pos
  have hW : star W * W = 1 := Unitary.coe_star_mul_self _
  have hW' : W * star W = 1 := Unitary.coe_mul_star_self _
  have hW2 : ∀ X : Matrix (r × a) (r × a) ℂ, star W * (W * X) = X := by
    intro X; rw [← Matrix.mul_assoc, hW, Matrix.one_mul]
  have hW3 : ∀ X : Matrix (r × a) (r × a) ℂ, W * (star W * X) = X := by
    intro X; rw [← Matrix.mul_assoc, hW', Matrix.one_mul]
  have hmpow : ∀ p : ℝ, mpow A p = W * L313.Dp ev p * star W := fun p => L313.cfc_eigen A hAH _
  -- the unitary group `A^{it}` in the eigenbasis
  have hexpIt : ∀ t : ℝ, expIt t (mlog A) = W *
      diagonal (fun i => Complex.exp (((t * Real.log (ev i) : ℝ) : ℂ) * Complex.I)) * star W := by
    intro t
    have hlogc : ContinuousOn Real.log (spectrum ℝ A) :=
      Real.continuousOn_log.mono (fun x hx => (L313.spec_pos A hApd x hx).ne')
    unfold expIt mlog
    have hAS : IsSelfAdjoint A := hAH
    rw [← cfc_comp' (fun x => Real.cos (t * x)) Real.log A (hf := hlogc) (ha := hAS),
      ← cfc_comp' (fun x => Real.sin (t * x)) Real.log A (hf := hlogc) (ha := hAS),
      L313.cfc_eigen A hAH, L313.cfc_eigen A hAH]
    have hd : diagonal (fun i => Complex.exp (((t * Real.log (ev i) : ℝ) : ℂ) * Complex.I)) =
        diagonal (fun i => ((Real.cos (t * Real.log (ev i)) : ℝ) : ℂ)) +
        Complex.I • diagonal (fun i => ((Real.sin (t * Real.log (ev i)) : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [diagonal_apply_eq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        ring
      · simp [diagonal_apply_ne _ hij]
    rw [hd, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  -- the case of an empty space `R ⊗ A`
  rcases isEmpty_or_nonempty (r × a) with hemp | hne
  · refine ⟨fun i => isEmptyElim i, ?_, L313.mu_isProbDensity s hs0⟩
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · ext i
      exact isEmptyElim i
    · simp [dotProduct]
  obtain ⟨i0⟩ := hne
  set M := adjointMap (idTensor r E) (mpow T s) with hMdef
  set Kmat := adjointMap (idTensor r E) (mpow T (s / 2)) with hKdef
  have hMpsd : M.PosSemidef := by
    rw [hMdef, hKE]; exact L313.kraus_psd KE _ (L313.mpow_psd T hT s)
  have hKpsd : Kmat.PosSemidef := by
    rw [hKdef, hKE]; exact L313.kraus_psd KE _ (L313.mpow_psd T hT (s / 2))
  have hNs : Nop E F s T =
      W * L313.Dp ev (-s / 2) * star W * M * (W * L313.Dp ev (-s / 2) * star W) := by
    show mpow A (-s / 2) * M * mpow A (-s / 2) = _
    rw [hmpow]
  have hNs2 : Nop E F (s / 2) T =
      W * L313.Dp ev (-s / 4) * star W * Kmat * (W * L313.Dp ev (-s / 4) * star W) := by
    show mpow A (-(s / 2) / 2) * Kmat * mpow A (-(s / 2) / 2) = _
    rw [hmpow, show -(s / 2) / 2 = -s / 4 by ring]
  -- `λ ≥ 0`
  have hNpsd : (Nop E F s T).PosSemidef := by
    show (mpow A (-s / 2) * M * mpow A (-s / 2)).PosSemidef
    have := hMpsd.conjTranspose_mul_mul_same (mpow A (-s / 2))
    rwa [(L313.mpow_psd A hApd (-s / 2)).1.eq] at this
  have hlam0 : 0 ≤ lam := by
    have he : IsUnitVec (Pi.single i0 (1 : ℂ) : (r × a) → ℂ) := by
      unfold IsUnitVec
      rw [dotProduct_single]
      simp
    have h1 : (((star (Pi.single i0 (1 : ℂ) : (r × a) → ℂ) ⬝ᵥ
        Nop E F s T *ᵥ (Pi.single i0 (1 : ℂ) : (r × a) → ℂ)).re : ℝ) : EReal) ≤
        lamMax (Nop E F s T) := by
      unfold lamMax
      exact le_iSup₂_of_le (f := fun (v : (r × a) → ℂ) (_ : IsUnitVec v) =>
        (((star v ⬝ᵥ Nop E F s T *ᵥ v).re : ℝ) : EReal)) _ he le_rfl
    have h2 : 0 ≤ (star (Pi.single i0 (1 : ℂ) : (r × a) → ℂ) ⬝ᵥ
        Nop E F s T *ᵥ (Pi.single i0 (1 : ℂ) : (r × a) → ℂ)).re :=
      (Complex.nonneg_iff.mp (hNpsd.dotProduct_mulVec_nonneg _)).1
    have h3 : ((0 : ℝ) : EReal) ≤ (lam : EReal) :=
      le_trans (EReal.coe_le_coe_iff.mpr h2) (h1.trans hlam)
    exact_mod_cast h3
  have hc₁ : 0 ≤ lam ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hlam0 _
  have hc : lam ^ (-(1 : ℝ) / 2) * lam ^ (-(1 : ℝ) / 2) = lam⁻¹ := by
    rcases hlam0.lt_or_eq with hpos | hzero
    · rw [← Real.rpow_add hpos, show -(1 : ℝ) / 2 + -(1 : ℝ) / 2 = -1 by ring,
        Real.rpow_neg_one]
    · rw [← hzero, Real.zero_rpow (by norm_num)]
      simp
  -- square-root comparison `E*(T^{s/2}) ≤ √(E*(T^s))`
  set S := msqrt M with hSdef
  have hSpsd : S.PosSemidef := L313.msqrt_psd M hMpsd
  have hSM : S * S = M := L313.msqrt_sq M hMpsd
  have hKS : (S - Kmat).PosSemidef := by
    refine L313.le_of_sq_le Kmat S hKpsd hSpsd ?_
    rw [hSM]
    have hX := (L313.mpow_psd T hT (s / 2)).1
    have hk := L313.kadison KE hKE1 (mpow T (s / 2)) hX
    rw [L313.mpow_half_sq T hT s, ← hKE, ← hKE] at hk
    exact hk
  -- the integrand in the eigenbasis of `A`
  have hPhiH : star W * H * W = 1 - ((lam⁻¹ : ℝ) : ℂ) •
      (L313.Dp ev (-s / 2) * (star W * M * W) * L313.Dp ev (-s / 2)) := by
    show star W * (1 - ((lam⁻¹ : ℝ) : ℂ) • Nop E F s T) * W = _
    rw [hNs]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hW]
    congr 2
    simp only [Matrix.mul_assoc, hW2, hW, Matrix.mul_one]
  have hPhiF : ∀ t i j, (star W * f t * W) i j = ((muDensity s t : ℝ) : ℂ) *
      (star W * H * W) i j *
        Complex.exp ((((Real.log (ev i) - Real.log (ev j)) * t : ℝ) : ℂ) * Complex.I) := by
    intro t i j
    have e : star W * f t * W = ((muDensity s t : ℝ) : ℂ) •
        (diagonal (fun i => Complex.exp (((t * Real.log (ev i) : ℝ) : ℂ) * Complex.I)) *
          (star W * H * W) *
          diagonal (fun i => Complex.exp (((-t * Real.log (ev i) : ℝ) : ℂ) * Complex.I))) := by
      show star W * (((muDensity s t : ℝ) : ℂ) •
        (expIt t (mlog A) * H * expIt (-t) (mlog A))) * W = _
      rw [hexpIt, hexpIt, Matrix.mul_smul, Matrix.smul_mul]
      have inner : ∀ (D1 D2 : Matrix (r × a) (r × a) ℂ),
          star W * (W * D1 * star W * H * (W * D2 * star W)) * W = D1 * (star W * H * W) * D2 := by
        intro D1 D2
        simp only [Matrix.mul_assoc, hW2, hW, Matrix.mul_one]
      rw [inner]
    rw [e, Matrix.smul_apply, smul_eq_mul, L313.diagXdiag]
    rw [show Complex.exp ((((Real.log (ev i) - Real.log (ev j)) * t : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((t * Real.log (ev i) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((-t * Real.log (ev j) : ℝ) : ℂ) * Complex.I) by
      rw [← Complex.exp_add]; congr 1; push_cast; ring]
    ring
  have hMI : MatIntegrable f := by
    intro i j
    have e : ∀ t, f t i j = ∑ y, (∑ x, W i x * (star W * f t * W) x y) * (star W) y j := by
      intro t
      have : f t = W * (star W * f t * W) * star W := by
        simp only [Matrix.mul_assoc, hW', Matrix.mul_one, hW3]
      conv_lhs => rw [this]
      simp only [Matrix.mul_apply]
    simp_rw [e, hPhiF]
    refine integrable_finsetSum _ fun y _ =>
      Integrable.mul_const (integrable_finsetSum _ fun x _ => ?_) _
    exact (L313.mu_exp_integrable s hs0 ((star W * H * W) x y)
      (Real.log (ev x) - Real.log (ev y))).const_mul (W i x)
  have hIval : ∀ i j, (star W * matIntegral f * W) i j =
      (1 - ((lam⁻¹ : ℝ) : ℂ) • (L313.Dp ev (-s / 2) * (star W * M * W) *
        L313.Dp ev (-s / 2))) i j *
        (((Real.cosh (s * (Real.log (ev i) - Real.log (ev j)) / 4))⁻¹ : ℝ) : ℂ) := by
    intro i j
    rw [L313.phi_integral f hMI W i j]
    simp_rw [hPhiF]
    rw [L313.mu_exp_integral s hs0, hPhiH]
  refine ⟨hMI, ?_, L313.mu_isProbDensity s hs0⟩
  rw [hNs2]
  exact L313.core W hW hW' ev hev_pos s (lam ^ (-(1 : ℝ) / 2)) lam⁻¹ hc₁ hc Kmat S M
    (matIntegral f) hSpsd hSM hKS hIval
