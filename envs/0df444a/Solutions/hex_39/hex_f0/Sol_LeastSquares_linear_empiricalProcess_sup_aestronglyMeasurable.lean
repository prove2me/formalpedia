-- Prove2me | solution 1 for LeastSquares.linear_empiricalProcess_sup_aestronglyMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:24:13.759308+00:00
-- url     : https://prove2.me/submissions/d28cd695-73e2-4fdc-b31a-5401fc902316

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Definitions.hex_73.hex_fa.Def_SLT_LeastSquares_LinearRegression_EmpiricalProcess
import Theorems.hex_b1.hex_14.Thm_LeastSquares_linear_empiricalProcess_bddAbove
import Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
import Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
import Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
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
    (transform : ℝ → ℝ) (h_transform : ∀ y, transform y ≤ |y|)
    (h_cont : Continuous transform) :
    AEStronglyMeasurable (fun w => ⨆ g ∈ localizedBall (linearPredictorClass d) δ x,
      transform (empiricalProcess n x g w)) (stdGaussianPi n) := by
  set F := fun w => ⨆ g ∈ localizedBall (linearPredictorClass d) δ x, transform (empiricalProcess n x g w) with hF_def
  set f : ((EuclideanSpace ℝ (Fin d)) → ℝ) → (Fin n → ℝ) → ℝ := fun g w =>
    ⨆ (_ : g ∈ localizedBall (linearPredictorClass d) δ x), transform (empiricalProcess n x g w) with hf_def
  have h_bdd : ∀ w, BddAbove (Set.range fun g => f g w) := fun w => by
    simpa only [hf_def] using linear_empiricalProcess_bddAbove hn x hδ transform h_transform w
  have h_lsc : LowerSemicontinuous F := by
    rw [hF_def]
    have heq : (fun w => ⨆ g ∈ localizedBall (linearPredictorClass d) δ x, transform (empiricalProcess n x g w)) =
        fun w => ⨆ g, f g w := by ext w; simp only [hf_def]
    rw [heq]
    apply lowerSemicontinuous_ciSup h_bdd
    intro g; simp only [hf_def]
    by_cases hg : g ∈ localizedBall (linearPredictorClass d) δ x
    · have heq2 : (fun w => ⨆ (_ : g ∈ localizedBall (linearPredictorClass d) δ x), transform (empiricalProcess n x g w)) =
          (fun w => transform (empiricalProcess n x g w)) := by ext w; exact ciSup_pos hg
      rw [heq2]
      apply Continuous.lowerSemicontinuous
      apply h_cont.comp
      unfold empiricalProcess
      apply continuous_const.mul
      apply continuous_finsetSum _ (fun i _ => continuous_apply i |>.mul continuous_const)
    · have heq2 : (fun w => ⨆ (_ : g ∈ localizedBall (linearPredictorClass d) δ x), transform (empiricalProcess n x g w)) =
          fun _ => (0 : ℝ) := by ext w; rw [ciSup_neg hg, Real.sSup_empty]
      rw [heq2]; exact lowerSemicontinuous_const
  exact h_lsc.measurable.aestronglyMeasurable
end LeastSquares
