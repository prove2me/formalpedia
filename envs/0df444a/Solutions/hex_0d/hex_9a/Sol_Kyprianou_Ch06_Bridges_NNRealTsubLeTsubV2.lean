-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.NNRealTsubLeTsubV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T15:08:01.10318+00:00
-- url     : https://prove2.me/submissions/f1f325c2-dee9-4ff1-9d59-cc5862fd95b6

import Mathlib.Data.NNReal.Basic
set_option autoImplicit false

theorem solution (a b s : NNReal) (h : a ≤ b) : a - s ≤ b - s := by
  exact tsub_le_tsub_right h s
