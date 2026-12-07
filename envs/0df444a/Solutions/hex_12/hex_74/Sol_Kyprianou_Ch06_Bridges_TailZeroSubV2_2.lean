-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.TailZeroSubV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:42.023753+00:00
-- url     : https://prove2.me/submissions/715f9020-3d3b-49dd-8ba9-647c8f15f99a

import Mathlib.Data.NNReal.Defs
open scoped NNReal
set_option autoImplicit false
theorem solution
    (s : NNReal) : (0 : NNReal) - s = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
