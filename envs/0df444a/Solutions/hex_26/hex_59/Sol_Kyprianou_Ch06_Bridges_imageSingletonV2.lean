-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.imageSingletonV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T11:28:34.759575+00:00
-- url     : https://prove2.me/submissions/a65d79e0-b668-47e8-9329-0c96450978a0

import Mathlib
set_option autoImplicit false
theorem solution (α β : Type) (f : α → β) (a : α) :
    f '' {a} = {f a} := by
  simp
