-- Prove2me | solution 1 for Sublemma.MO.mo_380192
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T01:30:56.750334+00:00
-- url     : https://prove2.me/submissions/dd5590e6-8c44-47b8-9b77-6511a276b1f2

import Mathlib

set_option autoImplicit false


theorem solution : ∀ (a : ℤ) (k j : ℕ), j ≤ k → ∃ z : ℤ,
    (k.factorial : ℚ) * ((a : ℚ)^j / (j.factorial : ℚ)) = z := by
  intro a k j hjk
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hjk
  refine ⟨a ^ j * (c : ℤ), ?_⟩
  have hj : (j.factorial : ℚ) ≠ 0 := by positivity
  rw [hc]
  push_cast
  field_simp <;> ring
