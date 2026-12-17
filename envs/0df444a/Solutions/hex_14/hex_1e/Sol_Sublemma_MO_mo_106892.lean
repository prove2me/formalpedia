-- Prove2me | solution 1 for Sublemma.MO.mo_106892
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T23:59:49.476349+00:00
-- url     : https://prove2.me/submissions/5d624005-7510-444d-a0a1-86026ac85d7d

import Mathlib

set_option autoImplicit false

theorem solution : ∀ a b c d : ℝ, a ≤ b → c ≤ d →
    (b < c ↔ a < c ∧ a < d ∧ b < c ∧ b < d) := by
  grind
