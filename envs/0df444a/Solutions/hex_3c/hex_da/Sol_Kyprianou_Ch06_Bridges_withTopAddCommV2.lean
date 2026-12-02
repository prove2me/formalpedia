-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.withTopAddCommV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T08:49:54.431773+00:00
-- url     : https://prove2.me/submissions/b1730e6e-aa96-412f-ae86-f4f1905a23f7

import Mathlib
set_option autoImplicit false

theorem solution (a b : WithTop NNReal) : a + b = b + a := by
  exact add_comm a b
