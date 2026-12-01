-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftSubPosV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:52:12.096962+00:00
-- url     : https://prove2.me/submissions/f4dafadb-a794-4496-b327-dd242e0f1270

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (s a : NNReal) (h : s < a) : 0 < a - s := by
  exact tsub_pos_of_lt h
