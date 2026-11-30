-- Prove2me | solution 1 for LeastSquares.Z_expectation_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:35:17.079193+00:00
-- url     : https://prove2.me/submissions/9e8ac35e-5099-44e7-8d9f-fc19b91df349

import Definitions.hex_ea.hex_ec.Def_SLT_LeastSquares_BasicInequality
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Definitions.hex_45.hex_dc.Def_SLT_LeastSquares_CriticalRadius
import Definitions.hex_88.hex_db.Def_SLT_GaussianLipConcen
import Definitions.hex_8f.hex_60.Def_SLT_LeastSquares_MasterErrorBound
import Theorems.hex_29.hex_7b.Thm_LeastSquares_Z_le_sigma_mul_localComplexity
import Theorems.hex_df.hex_61.Thm_LeastSquares_gaussian_complexity_monotone


set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {n : ℕ} {X : Type*}
namespace LeastSquares
theorem _root_.solution (hn : 0 < n) {σ δ_star u : ℝ}
    (hσ : 0 < σ) (hδ : 0 < δ_star) (hu : 0 < u) (hδu : δ_star ≤ u)
    (H : Set (X → ℝ)) (hH : IsStarShaped H) (x : Fin n → X)
    (hCI : satisfiesCriticalInequality n σ δ_star H x)
    -- Integrability and boundedness hypotheses
    (hint_u : Integrable (fun w => ⨆ h ∈ localizedBall H u x,
        |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)|) (stdGaussianPi n))
    (hint_δ : Integrable (fun w => ⨆ h ∈ localizedBall H δ_star x,
        |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)|) (stdGaussianPi n))
    (hbdd : ∀ w : Fin n → ℝ, BddAbove {y | ∃ h ∈ localizedBall H u x,
        y = |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)|}) :
    ∫ w, Z_supremum n σ H u x w ∂(stdGaussianPi n) ≤ u * δ_star := by
  -- Step 1: E[Z(u)] ≤ σ G_n(u)
  have h1 : ∫ w, Z_supremum n σ H u x w ∂(stdGaussianPi n) ≤
      σ * LocalGaussianComplexity n H u x := by
    have h_pw : ∀ w, Z_supremum n σ H u x w ≤
        σ * (⨆ g ∈ localizedBall H u x, |(n : ℝ)⁻¹ * ∑ i, w i * g (x i)|) :=
      fun w => Z_le_sigma_mul_localComplexity n hn σ H u x w hσ
    have h_int_bound : ∫ w, Z_supremum n σ H u x w ∂(stdGaussianPi n) ≤
        ∫ w, σ * (⨆ g ∈ localizedBall H u x, |(n : ℝ)⁻¹ * ∑ i, w i * g (x i)|) ∂(stdGaussianPi n) := by
      apply integral_mono_of_nonneg
      · -- Z is nonneg
        apply ae_of_all
        intro w
        unfold Z_supremum
        apply Real.iSup_nonneg
        intro g
        apply Real.iSup_nonneg
        intro _
        exact abs_nonneg _
      · -- σ * sup is integrable
        exact hint_u.const_mul σ
      · -- pointwise bound
        apply ae_of_all
        exact h_pw
    -- Factor out σ from integral
    rw [integral_const_mul] at h_int_bound
    exact h_int_bound
  -- Step 2: Use monotonicity to get G_n(u)/u ≤ G_n(δ*)/δ*
  have h_mono : LocalGaussianComplexity n H u x / u ≤
      LocalGaussianComplexity n H δ_star x / δ_star :=
    gaussian_complexity_monotone hH hδ hu hδu hint_u hint_δ hbdd
  -- Step 3: Use critical inequality G_n(δ*)/δ* ≤ δ*/(2σ)
  have h_CI : LocalGaussianComplexity n H δ_star x / δ_star ≤ δ_star / (2 * σ) := hCI
  -- Step 4: Chain the inequalities
  calc ∫ w, Z_supremum n σ H u x w ∂(stdGaussianPi n)
      ≤ σ * LocalGaussianComplexity n H u x := h1
    _ = σ * u * (LocalGaussianComplexity n H u x / u) := by field_simp
    _ ≤ σ * u * (LocalGaussianComplexity n H δ_star x / δ_star) := by
        apply mul_le_mul_of_nonneg_left h_mono; positivity
    _ ≤ σ * u * (δ_star / (2 * σ)) := by
        apply mul_le_mul_of_nonneg_left h_CI; positivity
    _ = u * δ_star / 2 := by field_simp
    _ ≤ u * δ_star := by linarith [mul_pos hu hδ]
end LeastSquares
