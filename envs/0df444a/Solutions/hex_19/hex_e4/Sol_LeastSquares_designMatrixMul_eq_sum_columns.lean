-- Prove2me | solution 1 for LeastSquares.designMatrixMul_eq_sum_columns
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:19:58.354768+00:00
-- url     : https://prove2.me/submissions/d2072719-c7f5-407d-809b-e606b1ecc114

import Definitions.hex_81.hex_90.Def_SLT_LeastSquares_L1Regression_L1ShiftedClass
import Definitions.hex_9b.hex_d8.Def_SLT_LeastSquares_LinearRegression_DesignMatrix
import Definitions.hex_94.hex_49.Def_SLT_LeastSquares_L1Regression_L1DesignMatrix
import Theorems.hex_8b.hex_2f.Thm_LeastSquares_designMatrixMul_apply_sum_columns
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
theorem _root_.solution (x : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) :
    designMatrixMul x θ = ∑ j : Fin d, (θ j) • designMatrixColumn x j := by
  ext i
  rw [designMatrixMul_apply_sum_columns]
  -- Show: ∑ j, θ j * (designMatrixColumn x j) i = (∑ j, θ j • designMatrixColumn x j) i
  -- (∑ j, c_j • v_j) i = ∑ j, c_j * v_j i  for EuclideanSpace
  conv_rhs => rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
end LeastSquares
