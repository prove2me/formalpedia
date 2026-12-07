-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.imageSingletonV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:05:51.568306+00:00
-- url     : https://prove2.me/submissions/db39bc6e-d2d8-4015-a15c-d2c6b4fa2b4d

import Mathlib
set_option autoImplicit false
theorem solution
    (α β : Type) (f : α → β) (a : α) :
    f '' {a} = {f a} := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
