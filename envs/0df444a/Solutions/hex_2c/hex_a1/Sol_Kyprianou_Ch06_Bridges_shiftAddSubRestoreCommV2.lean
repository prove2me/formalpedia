-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftAddSubRestoreCommV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:54:14.160428+00:00
-- url     : https://prove2.me/submissions/f6aceb83-cff4-4816-9615-fa65d8296e48

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (s a : NNReal) (h : s ≤ a) : s + (a - s) = a := by
  rw [add_comm, tsub_add_cancel_of_le h]
