-- Prove2me | solution 1 for Sublemma.MO.mo_297439
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T23:58:35.496313+00:00
-- url     : https://prove2.me/submissions/e172b9e7-0544-43da-81c4-552f6f922f2f

import Mathlib

set_option autoImplicit false

/-!
# `(|z|² - |w|²)² + |2 z w̄|² = (|z|² + |w|²)²`

Expand in real and imaginary parts.
-/

theorem solution : ∀ z w : ℂ,
    (Complex.normSq z - Complex.normSq w) ^ 2 +
      (2 * (z * star w).re) ^ 2 + (2 * (z * star w).im) ^ 2 =
      (Complex.normSq z + Complex.normSq w) ^ 2 := by
  intro z w
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring
