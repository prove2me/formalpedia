-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftLtOfLeOfLtOfLeV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T04:00:20.109092+00:00
-- url     : https://prove2.me/submissions/2e57d5fe-e1a7-4a39-9ae0-05fe39d9a9aa

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (a b c d : NNReal) (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d) : a < d := by
  exact lt_of_le_of_lt hab (lt_of_lt_of_le hbc hcd)
