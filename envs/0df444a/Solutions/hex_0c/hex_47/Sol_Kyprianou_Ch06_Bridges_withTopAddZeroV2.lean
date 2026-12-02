-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.withTopAddZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T08:52:59.335159+00:00
-- url     : https://prove2.me/submissions/e24fa438-c8f7-4714-ab3e-9ad00b18a471

import Mathlib
set_option autoImplicit false

theorem solution (a : WithTop NNReal) : a + 0 = a := by
  exact add_zero a
