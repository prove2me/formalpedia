-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.univUnionV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:42:19.579167+00:00
-- url     : https://prove2.me/submissions/97f79783-632e-4018-a849-dfe1c0ca9262

import Mathlib
set_option autoImplicit false
theorem solution (α : Type) (S : Set α) : Set.univ ∪ S = Set.univ := by
  simp
