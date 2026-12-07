-- Prove2me | solution 2 for LeastSquares.designMatrixColumn_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:01:52.276565+00:00
-- url     : https://prove2.me/submissions/b08a09d9-7334-41c0-81bb-2e7b6f8f7d0d

import Definitions.hex_81.hex_90.Def_SLT_LeastSquares_L1Regression_L1ShiftedClass
import Definitions.hex_9b.hex_d8.Def_SLT_LeastSquares_LinearRegression_DesignMatrix
import Definitions.hex_94.hex_49.Def_SLT_LeastSquares_L1Regression_L1DesignMatrix
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
theorem solution (x : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin d) (i : Fin n) :
    (designMatrixColumn x j) i = (x i) j := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
