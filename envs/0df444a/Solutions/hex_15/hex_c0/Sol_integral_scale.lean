-- Prove2me | solution 1 for integral_scale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:24:36.67694+00:00
-- url     : https://prove2.me/submissions/c1ab84cc-3d7b-4d98-baee-fd8b4930f5fd

import Mathlib
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
theorem _root_.solution {f : ℝ → ℝ} {δ : ℝ} (_hδ : 0 < δ) (_hf : IntervalIntegrable f volume 0 δ) :
    ∫ s in (0 : ℝ)..δ, f s = δ * ∫ u in (0 : ℝ)..1, f (δ * u) := by
  -- Use substitution s = δ * u
  have h := @intervalIntegral.mul_integral_comp_mul_left 0 1 f δ
  simp only [mul_zero, mul_one] at h
  exact h.symm
