-- Prove2me | solution 1 for sqrt_log_one_plus_two_div_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:35:23.938843+00:00
-- url     : https://prove2.me/submissions/168301fb-c751-4aa4-9f97-f43be6cab2d3

import Mathlib
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
import Theorems.hex_b0.hex_78.Thm_log_one_plus_two_div_le
import Theorems.hex_e4.hex_2f.Thm_sqrt_add_le

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
theorem _root_.solution {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    Real.sqrt (Real.log (1 + 2 / u)) ≤
    Real.sqrt (Real.log 3) + Real.sqrt (-Real.log u) := by
  have hlog_one_u : Real.log (1 / u) = -Real.log u := by
    rw [one_div, Real.log_inv]
  have h_log_bound := log_one_plus_two_div_le hu.1 (le_of_lt hu.2)
  rw [hlog_one_u] at h_log_bound
  have hlog3_nonneg : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)
  have hneg_log_nonneg : 0 ≤ -Real.log u := by
    rw [neg_nonneg]
    exact Real.log_nonpos (le_of_lt hu.1) (le_of_lt hu.2)
  calc Real.sqrt (Real.log (1 + 2 / u))
      ≤ Real.sqrt (Real.log 3 + (-Real.log u)) := Real.sqrt_le_sqrt h_log_bound
    _ ≤ Real.sqrt (Real.log 3) + Real.sqrt (-Real.log u) :=
        sqrt_add_le hlog3_nonneg hneg_log_nonneg
