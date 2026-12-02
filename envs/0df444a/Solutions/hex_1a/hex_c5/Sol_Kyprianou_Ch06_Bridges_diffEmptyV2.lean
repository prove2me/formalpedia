-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.diffEmptyV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:53:09.195628+00:00
-- url     : https://prove2.me/submissions/f2cac9d5-7ba4-4395-8279-1007eb6c74ef

import Mathlib
set_option autoImplicit false
theorem solution (α : Type) (S : Set α) : S \ (∅ : Set α) = S := by
  simp
