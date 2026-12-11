-- Prove2me | solution 1 for FiniteEnergyPlane.integral_image_circleMap_sector_eq
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-11T16:04:04.094215+00:00
-- url     : https://prove2.me/submissions/d43e916b-c871-48eb-b7ac-63739df6f211

import Mathlib

open MeasureTheory Set
open scoped Real

namespace FiniteEnergyPlane

theorem gbflx_circleMap_eq_polarCoord_symm (p : ℝ × ℝ) :
    circleMap 0 p.1 p.2 = Complex.measurableEquivRealProd.symm (polarCoord.symm p) := by
  rw [Complex.measurableEquivRealProd_symm_polarCoord_symm_apply, Complex.polarCoord_symm_apply,
    circleMap, zero_add, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem gbflx_injOn_circleMap {a b α β : ℝ} (ha : 0 ≤ a) (hβ : β ≤ α + 2 * π) :
    InjOn (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) (Ioo a b ×ˢ Ioo α β) := by
  rintro ⟨r, θ⟩ ⟨hr, hθ⟩ ⟨r', θ'⟩ ⟨hr', hθ'⟩ h
  simp only at h hr hθ hr' hθ'
  have hr0 : 0 < r := lt_of_le_of_lt ha hr.1
  have hr0' : 0 < r' := lt_of_le_of_lt ha hr'.1
  have hrr : r = r' := by
    have := congrArg norm h
    rwa [norm_circleMap_zero, norm_circleMap_zero, abs_of_pos hr0, abs_of_pos hr0'] at this
  subst hrr
  have he : Complex.exp (θ * Complex.I) = Complex.exp (θ' * Complex.I) := by
    have h' : (r : ℂ) * Complex.exp (θ * Complex.I) = (r : ℂ) * Complex.exp (θ' * Complex.I) := by
      simpa [circleMap] using h
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr0.ne') h'
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  have hk' : θ = θ' + k * (2 * π) := by
    have := congrArg Complex.im hk
    simp at this
    linarith
  have hk1 : (k : ℝ) < 1 := by
    by_contra hcon
    push_neg at hcon
    have h3 : (1 : ℝ) * π ≤ k * π := mul_le_mul_of_nonneg_right hcon Real.pi_pos.le
    have hd : θ - θ' = 2 * (k * π) := by rw [hk']; ring
    linarith [hθ.1, hθ.2, hθ'.1, hθ'.2]
  have hk2 : (-1 : ℝ) < k := by
    by_contra hcon
    push_neg at hcon
    have h3 : k * π ≤ (-1 : ℝ) * π := mul_le_mul_of_nonneg_right hcon Real.pi_pos.le
    have hd : θ - θ' = 2 * (k * π) := by rw [hk']; ring
    linarith [hθ.1, hθ.2, hθ'.1, hθ'.2]
  have hk0 : k = 0 := by
    have h1 : k < 1 := by exact_mod_cast hk1
    have h2 : -1 < k := by exact_mod_cast hk2
    omega
  subst hk0
  simp only [Int.cast_zero, zero_mul, add_zero] at hk'
  rw [hk']

/-- Change of variables to polar coordinates on an open annular sector of opening at most `2π`. -/
theorem integral_image_circleMap_sector_eq_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) {a b α β : ℝ} (ha : 0 ≤ a) (hβ : β ≤ α + 2 * π) :
    ∫ z in (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) '' (Ioo a b ×ˢ Ioo α β), f z =
      ∫ p in Ioo a b ×ˢ Ioo α β, p.1 • f (circleMap 0 p.1 p.2) := by
  set S := Ioo a b ×ˢ Ioo α β with hS
  have hSm : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have himg : (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) '' S =
      Complex.measurableEquivRealProd.symm '' (polarCoord.symm '' S) := by
    rw [image_image]
    exact image_congr fun p _ => gbflx_circleMap_eq_polarCoord_symm p
  have hinj : InjOn polarCoord.symm S := by
    intro p hp q hq h
    apply gbflx_injOn_circleMap ha hβ hp hq
    simp only [gbflx_circleMap_eq_polarCoord_symm, h]
  rw [himg, (Complex.volume_preserving_equiv_real_prod.symm).setIntegral_image_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding,
    integral_image_eq_integral_abs_det_fderiv_smul volume hSm
      (fun p _ => (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt) hinj]
  refine setIntegral_congr_fun hSm fun p hp => ?_
  simp only [det_fderivPolarCoordSymm, Function.comp_apply]
  rw [abs_of_pos (lt_of_le_of_lt ha hp.1.1), gbflx_circleMap_eq_polarCoord_symm]

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Set
open scoped Real

theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) {a b α β : ℝ} (ha : 0 ≤ a) (hβ : β ≤ α + 2 * π) :
    ∫ z in (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) '' (Ioo a b ×ˢ Ioo α β), f z =
      ∫ p in Ioo a b ×ˢ Ioo α β, p.1 • f (circleMap 0 p.1 p.2) :=
  integral_image_circleMap_sector_eq_aux f ha hβ
