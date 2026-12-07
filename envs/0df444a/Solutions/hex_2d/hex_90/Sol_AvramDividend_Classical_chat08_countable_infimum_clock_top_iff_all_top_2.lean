-- Prove2me | solution 2 for AvramDividend.Classical.chat08_countable_infimum_clock_top_iff_all_top
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:05:17.600381+00:00
-- url     : https://prove2.me/submissions/2966a5c7-9b77-4e6d-96ca-c73cebcf8e2e

import Mathlib.Probability.Process.Stopping

open scoped NNReal ENNReal
theorem solution
    {Ω : Type*} (τ : ℕ → Ω → WithTop ℝ≥0) (ω : Ω) :
    (⨅ k : ℕ, τ k ω) = ⊤ ↔ ∀ k : ℕ, τ k ω = ⊤ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
