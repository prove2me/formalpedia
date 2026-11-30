-- Prove2me | solution 1 for LeastSquares.isLeastSquaresEstimator.le_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:07:22.548683+00:00
-- url     : https://prove2.me/submissions/0de04477-ec53-49c9-a275-ccf233289d1a

import Mathlib
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {X : Type*}
namespace LeastSquares
namespace isLeastSquaresEstimator
theorem _root_.solution {n : ℕ} {y : Fin n → ℝ} {F : Set (X → ℝ)} {x : Fin n → X}
    {f_hat : X → ℝ} (h : isLeastSquaresEstimator y F x f_hat) {f : X → ℝ} (hf : f ∈ F) :
    ∑ i, (y i - f_hat (x i))^2 ≤ ∑ i, (y i - f (x i))^2 :=
  h.2 f hf
end isLeastSquaresEstimator
end LeastSquares
