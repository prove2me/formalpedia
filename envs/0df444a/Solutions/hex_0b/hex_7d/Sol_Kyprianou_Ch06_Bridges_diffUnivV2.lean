-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.diffUnivV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:51:03.810618+00:00
-- url     : https://prove2.me/submissions/886f706a-630c-4b44-8f65-8c520689365e

import Mathlib
set_option autoImplicit false
theorem solution (α : Type) (S : Set α) : S \ Set.univ = (∅ : Set α) := by
  simp
