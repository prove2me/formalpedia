-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.addTsubCancelV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:33:59.032034+00:00
-- url     : https://prove2.me/submissions/804b17c2-711b-4512-adc4-8510c421bf03

import Mathlib
set_option autoImplicit false
open scoped NNReal
theorem solution (s a : NNReal) (h : s ≤ a) : s + (a - s) = a := by
  exact add_tsub_cancel_of_le h
