-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.TailZeroSubV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T13:08:42.821154+00:00
-- url     : https://prove2.me/submissions/521251b0-5083-4cc0-9118-3915751dec4a

import Mathlib
open scoped NNReal
set_option autoImplicit false

theorem solution (s : NNReal) : (0 : NNReal) - s = 0 := by
  simp
