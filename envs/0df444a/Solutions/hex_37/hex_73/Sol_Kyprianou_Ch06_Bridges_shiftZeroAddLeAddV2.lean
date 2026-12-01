-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftZeroAddLeAddV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:27:50.882628+00:00
-- url     : https://prove2.me/submissions/8db81516-a4b5-4003-a5c8-0132abe8837d

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (s t : NNReal) : 0 + s ≤ t + s := by
  gcongr
  exact bot_le
