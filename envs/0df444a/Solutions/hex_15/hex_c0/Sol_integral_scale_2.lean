-- Prove2me | solution 2 for integral_scale
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:34:56.270483+00:00
-- url     : https://prove2.me/submissions/11501119-c238-4411-8ad8-bbf350f3593b

import Mathlib
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
theorem solution {f : ℝ → ℝ} {δ : ℝ} (_hδ : 0 < δ) (_hf : IntervalIntegrable f volume 0 δ) :
    ∫ s in (0 : ℝ)..δ, f s = δ * ∫ u in (0 : ℝ)..1, f (δ * u) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
