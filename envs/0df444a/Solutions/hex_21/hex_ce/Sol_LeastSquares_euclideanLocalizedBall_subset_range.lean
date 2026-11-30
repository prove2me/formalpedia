-- Prove2me | solution 1 for LeastSquares.euclideanLocalizedBall_subset_range
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:24:34.632071+00:00
-- url     : https://prove2.me/submissions/9137ef8e-7243-4897-8f25-179186ab50b6

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution (x : Fin n → EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    euclideanLocalizedBall n d δ x ⊆ designMatrixRange n d x := by
  intro v hv
  unfold euclideanLocalizedBall at hv
  exact hv.2
end LeastSquares
