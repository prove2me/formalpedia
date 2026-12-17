-- Prove2me | solution 1 for Sublemma.MO.mo_172405
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T23:59:24.438481+00:00
-- url     : https://prove2.me/submissions/e45d57e2-2f20-43bf-8f85-8fdc3cfad892

import Mathlib

set_option autoImplicit false

open scoped Pointwise

open scoped Pointwise

-- AA^{-1}A contains A, witnessed by a*a^{-1}*a=a.
theorem solution : ∀ (G : Type) [Group G], ∀ A : Set G, A ⊆ (A * A⁻¹) * A := by
  intro G _ A x hx
  have hi : x⁻¹ ∈ A⁻¹ := Set.inv_mem_inv.mpr hx
  simpa [mul_inv_cancel] using
    (Set.mul_mem_mul (Set.mul_mem_mul hx hi) hx :
      (x * x⁻¹) * x ∈ (A * A⁻¹) * A)
