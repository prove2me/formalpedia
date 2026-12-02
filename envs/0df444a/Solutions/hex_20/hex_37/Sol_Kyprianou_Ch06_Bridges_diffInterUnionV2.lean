-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.diffInterUnionV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T11:44:53.143772+00:00
-- url     : https://prove2.me/submissions/9ee30ca5-5569-47b2-a4be-8cb7982200ea

import Mathlib
set_option autoImplicit false
theorem solution (α : Type) (s t u : Set α) :
    s \ (t ∩ u) = (s \ t) ∪ (s \ u) := by
  ext x
  simp
  tauto
