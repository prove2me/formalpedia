-- Prove2me | solution 2 for AvramDividend.Classical.chat04_countable_shifted_future_reserve_upper_survival_measurable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:01:42.12201+00:00
-- url     : https://prove2.me/submissions/c3c9006e-992d-456e-a05e-20600a61b2c5

import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set
open scoped NNReal ENNReal
theorem solution
    (τ : ℕ → ℝ≥0) (T : ℝ≥0) (a : ℝ) :
    MeasurableSet
      {z : ℝ × (ℝ≥0 → ℝ) |
        ∀ j : ℕ, τ j ≤ T → z.1 + z.2 (τ j) ≤ a} := by 
  first | continuity | measurability | simp
