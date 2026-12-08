-- Prove2me | solution 2 for AvramDividend.Classical.measurableSet_countable_schedule_negative_near_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:12:23.484516+00:00
-- url     : https://prove2.me/submissions/43c8394d-c673-4e90-847a-613c35182fc5

import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Topology.Order.OrderClosed

open MeasureTheory Set
open scoped NNReal
theorem solution
    (times horizons : ℕ → ℝ≥0) :
    MeasurableSet
      {f : ℝ≥0 → ℝ | ∀ n : ℕ, ∃ m : ℕ,
        times m < horizons n ∧ f (times m) < 0} := by
  first
  | fun_prop
  | continuity
  | measurability
  | (intro; fun_prop)
  | simp_all
  | aesop
