-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.shiftZeroAddV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:20.077833+00:00
-- url     : https://prove2.me/submissions/0e01dc31-3601-461f-ad57-99580c4dfb2b

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal
theorem solution (s : NNReal) : 0 + s = s := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
