-- Prove2me | solution 2 for LeastSquares.euclideanToEmpirical_empiricalToEuclidean
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:08:29.216478+00:00
-- url     : https://prove2.me/submissions/a0a33618-25c7-4a23-8441-bf1426cdf738

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
theorem solution (v : EmpiricalSpace n) :
    euclideanToEmpirical n (empiricalToEuclidean n v) = v := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
