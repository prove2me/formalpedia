-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.ennrealOfRealExpNonnegV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:50:07.973688+00:00
-- url     : https://prove2.me/submissions/c9931611-2cdf-4883-8063-c860b42d5558

import Mathlib
set_option autoImplicit false
open scoped NNReal ENNReal

theorem solution (x : Real) : 0 ≤ ENNReal.ofReal (Real.exp x) := by
  exact bot_le
