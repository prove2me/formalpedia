-- Prove2me | solution 1 for Auto.aux_mainTwisted_ennreal_add_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:35:48.467713+00:00
-- url     : https://prove2.me/submissions/7d16691f-4d79-47dd-ba27-a5a212b251c6

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution(u v : ℝ≥0∞) :
    (u + v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by
  rcases eq_or_ne u ⊤ with rfl | hu
  · simp
  rcases eq_or_ne v ⊤ with rfl | hv
  · simp
  lift u to ℝ≥0 using hu
  lift v to ℝ≥0 using hv
  have : ((u : ℝ) + v) ^ 2 ≤ 2 * ((u : ℝ) ^ 2 + (v : ℝ) ^ 2) := by nlinarith [sq_nonneg ((u : ℝ) - v)]
  have h2 : (u + v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by exact_mod_cast this
  exact_mod_cast h2
