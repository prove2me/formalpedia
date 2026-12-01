-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftAddRightCommV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:21:14.207283+00:00
-- url     : https://prove2.me/submissions/7711ffe5-2094-4bdc-8ab2-eb623f9c94de

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (a b c : NNReal) : (a + b) + c = (a + c) + b := by
  exact add_right_comm a b c
