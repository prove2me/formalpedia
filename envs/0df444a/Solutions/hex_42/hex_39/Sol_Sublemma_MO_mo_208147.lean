-- Prove2me | solution 1 for Sublemma.MO.mo_208147
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T23:59:06.755489+00:00
-- url     : https://prove2.me/submissions/170d679c-c1ae-43ee-86b1-97d7c4361f34

import Mathlib

set_option autoImplicit false

theorem solution : ∀ a b : ℤ, ∀ n : ℕ,
    (∃ x y : ℤ, a * x + b * y = n) ↔ a.gcd b ∣ n := by
  intro a b n
  constructor
  · rintro ⟨x, y, h⟩
    exact Int.gcd_dvd_iff.mpr ⟨x, y, h.symm⟩
  · intro h
    obtain ⟨x, y, hxy⟩ := Int.gcd_dvd_iff.mp h
    exact ⟨x, y, hxy.symm⟩
