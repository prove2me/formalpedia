-- Prove2me | solution 3 for AvramDividend.Classical.chat08_countable_infimum_clock_top_iff_all_top
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:06.673329+00:00
-- url     : https://prove2.me/submissions/03523770-f7d4-4e95-8edd-b23e52ad436d

import Mathlib.Probability.Process.Stopping

open scoped NNReal ENNReal
theorem solution
    {Ω : Type*} (τ : ℕ → Ω → WithTop ℝ≥0) (ω : Ω) :
    (⨅ k : ℕ, τ k ω) = ⊤ ↔ ∀ k : ℕ, τ k ω = ⊤ := by
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp)
  | (dsimp; try rfl; try simp)
  | ring
  | omega
  | grind
  | aesop
