-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.unionDiffV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:05:29.858509+00:00
-- url     : https://prove2.me/submissions/f26eec5a-33d4-46d2-b1b8-902fda0b55a0

import Mathlib
set_option autoImplicit false
theorem solution
    (α : Type) (s t : Set α) :
    s ∪ (t \ s) = s ∪ t := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
