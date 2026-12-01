-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.zeroLeOneRealV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:03:22.504786+00:00
-- url     : https://prove2.me/submissions/ae64ecd0-9a03-4042-a4bd-f6d071e0a86b

import Mathlib
set_option autoImplicit false
theorem solution : (0 : Real) ≤ 1 := by
  exact zero_le_one
