-- Prove2me | solution 3 for LeastSquares.euclideanToEmpirical_empiricalToEuclidean
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:06:37.679162+00:00
-- url     : https://prove2.me/submissions/24590346-b77e-4139-aff0-6dacd92ff6e7

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
theorem solution (v : EmpiricalSpace n) :
    euclideanToEmpirical n (empiricalToEuclidean n v) = v := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold euclideanToEmpirical; try unfold empiricalToEuclidean; first | rfl | ring | abel | norm_num | simp_all | grind)
