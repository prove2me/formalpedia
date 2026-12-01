-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftAddNonnegV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:56:22.439703+00:00
-- url     : https://prove2.me/submissions/6129b14d-bee7-459f-9ad3-a1820cb6c08c

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (a b : NNReal) : 0 ≤ a + b := by
  exact bot_le
