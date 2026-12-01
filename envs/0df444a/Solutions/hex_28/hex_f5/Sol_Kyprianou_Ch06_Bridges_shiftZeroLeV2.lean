-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftZeroLeV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:14:13.794069+00:00
-- url     : https://prove2.me/submissions/f496c516-db43-4e62-906f-692b063a3648

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (a : NNReal) : 0 ≤ a := by
  exact bot_le
