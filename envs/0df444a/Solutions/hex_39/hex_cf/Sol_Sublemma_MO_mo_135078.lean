-- Prove2me | solution 1 for Sublemma.MO.mo_135078
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T23:59:35.506492+00:00
-- url     : https://prove2.me/submissions/fe7b926c-58ba-4f94-b22c-1a866b881a98

import Mathlib

set_option autoImplicit false

theorem solution : (∀ a : ℂ, a ≠ 0 → ∀ T : ℝ,
    (∫ t : ℝ in 0..T, Complex.exp (a * t)) = (Complex.exp (a * T) - 1) / a) ∧
    (∀ T : ℝ, (∫ _t : ℝ in 0..T, (1 : ℂ)) = T) := by
  constructor
  · intro a ha T
    simpa using (integral_exp_mul_complex (a := 0) (b := T) (c := a) ha)
  · intro T
    simp
