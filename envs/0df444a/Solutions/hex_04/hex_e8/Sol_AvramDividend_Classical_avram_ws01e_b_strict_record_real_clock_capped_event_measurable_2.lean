-- Prove2me | solution 2 for AvramDividend.Classical.avram_ws01e_b_strict_record_real_clock_capped_event_measurable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:10:54.485464+00:00
-- url     : https://prove2.me/submissions/943d2ed8-8d2c-444c-a068-32da794219b0

import Mathlib

open MeasureTheory Set
open scoped NNReal ENNReal
theorem solution
    {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    (τ : Ω → ℝ≥0∞) (hτ : Measurable τ)
    (clock : Θ → ℝ) (hc : Measurable clock)
    (n : ℕ) :
    MeasurableSet {z : Ω × Θ |
      τ z.1 < (n : ℝ≥0∞) ∧
      τ z.1 < (Real.toNNReal (clock z.2) : ℝ≥0∞)} := by
  first
  | fun_prop
  | continuity
  | measurability
  | (intro; fun_prop)
  | simp_all
  | aesop
