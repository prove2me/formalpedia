-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.imageSingletonV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:42.470026+00:00
-- url     : https://prove2.me/submissions/705a8218-4aac-4ae7-b018-1a286f5b4ac1

import Mathlib
set_option autoImplicit false
theorem solution
    (α β : Type) (f : α → β) (a : α) :
    f '' {a} = {f a} := by
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; try ring; try abel)
  | (field_simp; ring)
  | (ext; simp)
  | grind
  | aesop
