-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.TailZeroLeV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T13:07:01.431177+00:00
-- url     : https://prove2.me/submissions/7b39bc46-9b8a-42b6-a5d5-eaaf1541ba76

import Mathlib
open scoped NNReal
set_option autoImplicit false

theorem solution (a : NNReal) : 0 ≤ a := by
  exact bot_le
