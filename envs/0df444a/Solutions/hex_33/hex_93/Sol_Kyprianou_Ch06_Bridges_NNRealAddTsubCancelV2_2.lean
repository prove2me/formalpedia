-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.NNRealAddTsubCancelV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:35.10895+00:00
-- url     : https://prove2.me/submissions/cd79e801-9c74-43d2-a184-3d27c9effebc

import Mathlib.Data.NNReal.Basic
set_option autoImplicit false
theorem solution
    (a b : NNReal) : (a + b) - b = a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
