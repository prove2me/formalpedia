-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.TailShiftLeSelfV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T13:10:56.663644+00:00
-- url     : https://prove2.me/submissions/bc6da766-5116-45c0-83b4-5251446559f0

import Mathlib
open scoped NNReal
set_option autoImplicit false

theorem solution (a s : NNReal) : a - s ≤ a := by
  exact tsub_le_self
