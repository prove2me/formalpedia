-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftZeroAddV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:18:54.957258+00:00
-- url     : https://prove2.me/submissions/68a97155-f66f-4590-8a18-96e9d096923e

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (s : NNReal) : 0 + s = s := by
  simp
