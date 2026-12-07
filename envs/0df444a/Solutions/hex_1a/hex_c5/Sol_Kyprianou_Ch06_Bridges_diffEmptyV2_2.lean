-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.diffEmptyV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:05:09.429998+00:00
-- url     : https://prove2.me/submissions/664e256c-709c-450a-abba-9e6615078822

import Mathlib
set_option autoImplicit false
theorem solution (α : Type) (S : Set α) : S \ (∅ : Set α) = S := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
