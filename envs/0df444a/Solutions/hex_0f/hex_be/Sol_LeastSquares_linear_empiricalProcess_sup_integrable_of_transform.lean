-- Prove2me | solution 1 for LeastSquares.linear_empiricalProcess_sup_integrable_of_transform
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:25:16.00637+00:00
-- url     : https://prove2.me/submissions/b8e44dec-4f2b-45c1-9f2d-200a4c743017

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Definitions.hex_73.hex_fa.Def_SLT_LeastSquares_LinearRegression_EmpiricalProcess
import Theorems.hex_b1.hex_14.Thm_LeastSquares_linear_empiricalProcess_bddAbove
import Theorems.hex_39.hex_f0.Thm_LeastSquares_linear_empiricalProcess_sup_aestronglyMeasurable
import Theorems.hex_b4.hex_5d.Thm_IsSubGaussianProcess_mono
import Theorems.hex_c9.hex_85.Thm_IsSubGaussianProcess_symm
import Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
import Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
import Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
import Theorems.hex_4a.hex_63.Thm_LeastSquares_empiricalProcess_le_delta_norm
import Theorems.hex_53.hex_f4.Thm_LeastSquares_euclideanNorm_nonneg
import Theorems.hex_c5.hex_e7.Thm_LeastSquares_linearPredictorClass_isStarShaped
import Theorems.hex_c5.hex_ef.Thm_LeastSquares_localGaussianComplexity_integrand_integrable
import Theorems.hex_8e.hex_db.Thm_LeastSquares_zero_mem_localizedBall_of_starShaped
attribute [local simp] LeastSquares.EmpiricalSpace.ofFun_toFun
attribute [local simp] LeastSquares.EmpiricalSpace.toFun_ofFun
attribute [local simp] LeastSquares.RegressionModel.response_apply



set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set GaussianMeasure
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 < δ)
    (transform : ℝ → ℝ) (h_transform_zero : transform 0 = 0) (h_transform_le : ∀ y, transform y ≤ |y|)
    (h_cont : Continuous transform) :
    Integrable (fun w => ⨆ g ∈ localizedBall (linearPredictorClass d) δ x,
      transform (empiricalProcess n x g w)) (stdGaussianPi n) := by
  have hstar : IsStarShaped (linearPredictorClass d) := linearPredictorClass_isStarShaped
  have hint := localGaussianComplexity_integrand_integrable n (linearPredictorClass d) δ hδ x
  have h0 : (0 : (EuclideanSpace ℝ (Fin d)) → ℝ) ∈ localizedBall (linearPredictorClass d) δ x :=
    zero_mem_localizedBall_of_starShaped n (linearPredictorClass d) δ (le_of_lt hδ) x hstar
  -- The supremum is non-negative (since 0 ∈ ball and transform(Z(0)) = transform(0) = 0)
  have h_sup_nonneg : ∀ w, 0 ≤ ⨆ g ∈ localizedBall (linearPredictorClass d) δ x, transform (empiricalProcess n x g w) := by
    intro w
    have hZ0 : transform (empiricalProcess n x 0 w) = 0 := by simp [empiricalProcess, h_transform_zero]
    have hbdd := linear_empiricalProcess_bddAbove hn x hδ transform h_transform_le w
    calc (0 : ℝ) = transform (empiricalProcess n x 0 w) := hZ0.symm
      _ = ⨆ (_ : (0 : (EuclideanSpace ℝ (Fin d)) → ℝ) ∈ localizedBall (linearPredictorClass d) δ x),
          transform (empiricalProcess n x 0 w) := by simp [h0]
      _ ≤ ⨆ g ∈ localizedBall (linearPredictorClass d) δ x, transform (empiricalProcess n x g w) := le_ciSup hbdd 0
  have h_aesm := linear_empiricalProcess_sup_aestronglyMeasurable hn x hδ transform h_transform_le h_cont
  apply hint.mono h_aesm
  filter_upwards with w
  have h_sup_abs_nonneg : 0 ≤ ⨆ g ∈ localizedBall (linearPredictorClass d) δ x, |(n : ℝ)⁻¹ * ∑ i, w i * g (x i)| :=
    Real.iSup_nonneg (fun g => Real.iSup_nonneg (fun _ => abs_nonneg _))
  rw [Real.norm_eq_abs, abs_of_nonneg (h_sup_nonneg w), Real.norm_eq_abs, abs_of_nonneg h_sup_abs_nonneg]
  apply Real.iSup_le _ h_sup_abs_nonneg
  intro g
  apply Real.iSup_le _ h_sup_abs_nonneg
  intro hg
  have hbdd : BddAbove (Set.range fun g' => ⨆ (_ : g' ∈ localizedBall (linearPredictorClass d) δ x),
      |(n : ℝ)⁻¹ * ∑ i, w i * g' (x i)|) := by
    use δ / Real.sqrt n * euclideanNorm n w
    intro r hr; simp only [Set.mem_range] at hr; obtain ⟨g', rfl⟩ := hr
    by_cases hg' : g' ∈ localizedBall (linearPredictorClass d) δ x
    · simp only [ciSup_pos hg']; exact empiricalProcess_le_delta_norm n hn x (linearPredictorClass d) δ hδ g' hg' w
    · rw [ciSup_neg hg', Real.sSup_empty]
      apply mul_nonneg (div_nonneg (le_of_lt hδ) (Real.sqrt_nonneg _)) (euclideanNorm_nonneg _ _)
  calc transform (empiricalProcess n x g w)
      ≤ |empiricalProcess n x g w| := h_transform_le _
    _ = |(n : ℝ)⁻¹ * ∑ i, w i * g (x i)| := rfl
    _ = ⨆ (_ : g ∈ localizedBall (linearPredictorClass d) δ x), |(n : ℝ)⁻¹ * ∑ i, w i * g (x i)| := by simp [hg]
    _ ≤ ⨆ g' ∈ localizedBall (linearPredictorClass d) δ x, |(n : ℝ)⁻¹ * ∑ i, w i * g' (x i)| := le_ciSup hbdd g
end LeastSquares
