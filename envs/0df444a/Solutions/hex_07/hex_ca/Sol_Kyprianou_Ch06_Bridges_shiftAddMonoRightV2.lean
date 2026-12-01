-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftAddMonoRightV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:14:47.932073+00:00
-- url     : https://prove2.me/submissions/cd65ef14-cf0c-445f-b953-559e3ced54c2

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (a b c : NNReal) (h : a ≤ b) : a + c ≤ b + c := by
  gcongr
