-- Prove2me | solution 1 for Sublemma.MO.mo_120545
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T19:31:46.862194+00:00
-- url     : https://prove2.me/submissions/542db80e-d828-44b8-b88d-58e8e373dd80

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false

theorem solution : ∀ a b c d u v x : ℝ, a+b*x ≠ 0 → c+d*x ≠ 0 →
    (u/(a+b*x) + v/(c+d*x) = 0 ↔ u*(c+d*x)+v*(a+b*x) = 0) := by
  intro a b c d u v x hA hC
  rw [div_add_div _ _ hA hC, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · linarith
    · exact absurd h (mul_ne_zero hA hC)
  · intro h
    left
    linarith
