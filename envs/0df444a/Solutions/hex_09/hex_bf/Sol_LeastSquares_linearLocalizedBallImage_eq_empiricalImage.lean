-- Prove2me | solution 1 for LeastSquares.linearLocalizedBallImage_eq_empiricalImage
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:04:57.189859+00:00
-- url     : https://prove2.me/submissions/e2cda1dc-c8d5-4da5-b6a5-fbd66c7587bc

import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_98.hex_4a.Def_SLT_LeastSquares_LinearRegression_EntropyIntegral

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution (x : Fin n → EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    linearLocalizedBallImage n d δ x =
    empiricalMetricImage n x '' localizedBall (linearPredictorClass d) δ x := by
  unfold linearLocalizedBallImage linearLocalizedBall
  rfl
end LeastSquares
