-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.withTopAddZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:35.308868+00:00
-- url     : https://prove2.me/submissions/999a0ca8-01cd-4032-917f-b42520bbf279

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
theorem solution (a : WithTop NNReal) : a + 0 = a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
