-- Prove2me | solution 1 for TwoDegenerateGraphs.hammingRetentionMeasure_integral_event_indicator
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-10-19T11:36:07.571959+00:00
-- url     : https://prove2.me/submissions/400435f7-8c76-4238-b7bb-9d89924d0511

import Mathlib
import Definitions.hex_da.hex_d1.Def_CompactnessAndDegeneracy
import Theorems.hex_79.hex_fa.Thm_TwoDegenerateGraphs_hammingRetentionMeasure_integral_eq_sum
import Theorems.hex_ff.hex_2e.Thm_TwoDegenerateGraphs_hammingRetentionMeasure_real_event_eq_sum

set_option autoImplicit true
open TwoDegenerateGraphs
open Filter Finset SimpleGraph
open scoped Topology
open Classical
namespace TwoDegenerateGraphs
theorem _root_.solution
    (dimension : ℕ)
    (event : Set (Set (Bool × HammingWord dimension))) :
    (∫ retained,
      (if retained ∈ event then (1 : ℝ) else 0)
        ∂hammingRetentionMeasure dimension) =
      (hammingRetentionMeasure dimension).real event := by
  rw [hammingRetentionMeasure_integral_eq_sum,
    hammingRetentionMeasure_real_event_eq_sum]
  apply Finset.sum_congr rfl
  intro retained _
  split_ifs <;> simp
end TwoDegenerateGraphs
