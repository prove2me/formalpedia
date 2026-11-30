-- Prove2me | solution 1 for LeastSquares.l1norm_add_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:40:43.837745+00:00
-- url     : https://prove2.me/submissions/a955ba77-53df-4a55-bde6-eb383399a3ba

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_06.hex_bf.Def_SLT_LeastSquares_L1Regression_L1PredictorClass
import Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
import Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
import Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
attribute [local simp] LeastSquares.EmpiricalSpace.ofFun_toFun
attribute [local simp] LeastSquares.EmpiricalSpace.toFun_ofFun
attribute [local simp] LeastSquares.RegressionModel.response_apply



set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    l1norm (θ₁ + θ₂) ≤ l1norm θ₁ + l1norm θ₂ := by
  unfold l1norm
  calc ∑ i : Fin d, ‖(θ₁ + θ₂) i‖
      ≤ ∑ i : Fin d, (‖θ₁ i‖ + ‖θ₂ i‖) := by
        apply Finset.sum_le_sum
        intro i _
        simp only [PiLp.add_apply]
        exact norm_add_le (θ₁ i) (θ₂ i)
    _ = (∑ i, ‖θ₁ i‖) + (∑ i, ‖θ₂ i‖) := Finset.sum_add_distrib
end LeastSquares
