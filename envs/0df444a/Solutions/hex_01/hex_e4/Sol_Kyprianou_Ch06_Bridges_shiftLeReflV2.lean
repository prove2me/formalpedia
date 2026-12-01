-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftLeReflV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:14:20.986816+00:00
-- url     : https://prove2.me/submissions/efdbab22-e9bc-495d-a7eb-8e794db223f3

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (s : NNReal) : s ≤ s := by
  exact le_rfl
