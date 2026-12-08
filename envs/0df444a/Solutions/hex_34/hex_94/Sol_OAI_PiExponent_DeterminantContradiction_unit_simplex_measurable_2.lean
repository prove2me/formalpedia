-- Prove2me | solution 2 for OAI.PiExponent.DeterminantContradiction.unit_simplex_measurable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T00:04:41.914577+00:00
-- url     : https://prove2.me/submissions/08a11568-1f3b-4a0c-a1fd-49d7aaeccf0e

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open scoped BigOperators Topology
theorem solution
    (n : ℕ) :
    MeasurableSet
      ({x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i : Fin n, x i ≤ (1 : ℝ)} : Set (Fin n → ℝ)) := by 
  first | continuity | measurability | simp
