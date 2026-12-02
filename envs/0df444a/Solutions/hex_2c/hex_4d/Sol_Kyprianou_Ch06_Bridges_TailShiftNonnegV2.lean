-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.TailShiftNonnegV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T13:11:51.260078+00:00
-- url     : https://prove2.me/submissions/b23cdee8-2b9f-45c1-801e-cce2c9aaa553

import Mathlib
open scoped NNReal
set_option autoImplicit false

theorem solution (a s : NNReal) : 0 ≤ a - s := by
  exact bot_le
