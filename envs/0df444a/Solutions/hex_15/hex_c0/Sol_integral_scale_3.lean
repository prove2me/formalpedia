-- Prove2me | solution 3 for integral_scale
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:21:31.622412+00:00
-- url     : https://prove2.me/submissions/4df0ff43-1579-44a5-810d-920b4a1fd0f2

import Mathlib
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
theorem solution {f : ℝ → ℝ} {δ : ℝ} (_hδ : 0 < δ) (_hf : IntervalIntegrable f volume 0 δ) :
    ∫ s in (0 : ℝ)..δ, f s = δ * ∫ u in (0 : ℝ)..1, f (δ * u) := by
  try intros
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | nlinarith
  | (simp_all; first | positivity | linarith | omega | norm_num | nlinarith)
  | grind
