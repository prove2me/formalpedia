-- Prove2me | solution 1 for LeastSquares.designMatrixMul_norm_le_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:24:12.042345+00:00
-- url     : https://prove2.me/submissions/89945fb6-55eb-4b83-9738-a4b107c1195d

import Definitions.hex_81.hex_90.Def_SLT_LeastSquares_L1Regression_L1ShiftedClass
import Definitions.hex_9b.hex_d8.Def_SLT_LeastSquares_LinearRegression_DesignMatrix
import Definitions.hex_94.hex_49.Def_SLT_LeastSquares_L1Regression_L1DesignMatrix
import Theorems.hex_19.hex_e4.Thm_LeastSquares_designMatrixMul_eq_sum_columns

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution (x : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) :
    ‖designMatrixMul x θ‖ ≤ ∑ j : Fin d, ‖θ j‖ * ‖designMatrixColumn x j‖ := by
  rw [designMatrixMul_eq_sum_columns]
  calc ‖∑ j, (θ j) • designMatrixColumn x j‖
      ≤ ∑ j, ‖(θ j) • designMatrixColumn x j‖ := norm_sum_le _ _
    _ = ∑ j, ‖θ j‖ * ‖designMatrixColumn x j‖ := by
        congr 1
        ext j
        rw [norm_smul, Real.norm_eq_abs]
end LeastSquares
