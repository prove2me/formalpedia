-- Prove2me | solution 1 for AutobidInapprox.welfare_gap_param_choice
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:05:52.720066+00:00
-- url     : https://prove2.me/submissions/26b6eab4-b465-4fd2-93bd-500d3815f126

import Mathlib

theorem solution (ε' : ℝ) (h0 : 0 < ε') (h1 : ε' ≤ 1) :
    ∃ ε δ : ℝ, 0 < ε ∧ ε < 1 ∧ 0 < δ ∧ (1 + ε) + (1 - 2 * ε) = 2 - ε ∧
      (2 - ε') * (1 + ε + 3 * δ) ≤ 2 - ε := by
  refine ⟨ε' / 9, ε' / 9, by positivity, by linarith, by positivity, by ring, ?_⟩
  nlinarith
