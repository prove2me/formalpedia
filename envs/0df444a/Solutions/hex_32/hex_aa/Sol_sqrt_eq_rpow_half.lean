-- Prove2me | solution 1 for sqrt_eq_rpow_half
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:00:02.481373+00:00
-- url     : https://prove2.me/submissions/00d6fa7e-508c-45e6-82bf-9fe712cb35fc

import Mathlib
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
theorem _root_.solution (t : ℝ) : Real.sqrt t = t ^ ((2 : ℝ)⁻¹) := by
  rw [Real.sqrt_eq_rpow, one_div]
