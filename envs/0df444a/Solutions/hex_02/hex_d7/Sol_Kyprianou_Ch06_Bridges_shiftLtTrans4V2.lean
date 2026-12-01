-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftLtTrans4V2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:58:26.768545+00:00
-- url     : https://prove2.me/submissions/6a1ccdf0-a3e4-4cc5-be73-6438054b92ec

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (a b c d : NNReal) (hab : a < b) (hbc : b < c) (hcd : c < d) : a < d := by
  exact lt_trans hab (lt_trans hbc hcd)
