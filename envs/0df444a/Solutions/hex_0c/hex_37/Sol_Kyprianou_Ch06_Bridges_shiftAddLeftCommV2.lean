-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftAddLeftCommV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:19:03.657078+00:00
-- url     : https://prove2.me/submissions/0bf43686-e216-4e19-b325-8755cdd304bb

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (a b c : NNReal) : a + (b + c) = b + (a + c) := by
  exact add_left_comm a b c
