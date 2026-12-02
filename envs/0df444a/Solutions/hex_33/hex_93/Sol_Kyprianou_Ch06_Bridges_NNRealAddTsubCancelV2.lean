-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.NNRealAddTsubCancelV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T14:05:13.238163+00:00
-- url     : https://prove2.me/submissions/1c6416fe-b714-4583-b046-45aa616d3282

import Mathlib.Data.NNReal.Basic
set_option autoImplicit false

theorem solution (a b : NNReal) : (a + b) - b = a := by
  simp
