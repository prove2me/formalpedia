-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftAddAssocV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:08:18.231299+00:00
-- url     : https://prove2.me/submissions/30a44f90-f02d-4d6f-9e00-5cfac47990af

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (a b c : NNReal) : (a + b) + c = a + (b + c) := by
  exact add_assoc a b c
