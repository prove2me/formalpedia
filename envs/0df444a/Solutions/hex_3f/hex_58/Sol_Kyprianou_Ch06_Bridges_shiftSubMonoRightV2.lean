-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftSubMonoRightV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:52:26.719238+00:00
-- url     : https://prove2.me/submissions/8b02196f-2c4f-4f4a-88a4-55ba71a6694f

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (a b s : NNReal) (h : a ≤ b) : a - s ≤ b - s := by
  exact tsub_le_tsub_right h s
