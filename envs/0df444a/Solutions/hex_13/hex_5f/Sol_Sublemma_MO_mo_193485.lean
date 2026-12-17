-- Prove2me | solution 1 for Sublemma.MO.mo_193485
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T23:59:17.414016+00:00
-- url     : https://prove2.me/submissions/33c388b5-d6e3-4879-901d-bab14404993c

import Mathlib

set_option autoImplicit false

theorem solution : (∀ c r : ℝ, r < 1/2 → ¬ (|0-c| < r ∧ |1-c| < r)) ∧
    (∀ r : ℝ, 0 < r → ∃ c₀ c₁ : ℝ, |0-c₀| < r ∧ |1-c₁| < r) := by
  constructor
  · intro c r hr ⟨h₀, h₁⟩
    have h₀ := abs_lt.mp h₀
    have h₁ := abs_lt.mp h₁
    linarith
  · intro r hr
    exact ⟨0, 1, by simpa using hr, by simpa using hr⟩
