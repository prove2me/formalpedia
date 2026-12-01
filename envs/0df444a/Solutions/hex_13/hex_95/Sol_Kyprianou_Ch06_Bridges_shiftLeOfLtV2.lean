-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftLeOfLtV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:21:21.569219+00:00
-- url     : https://prove2.me/submissions/2ad569da-21e5-48b2-a628-f956c51188ac

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (a b : NNReal) (h : a < b) : a ≤ b := by
  exact le_of_lt h
