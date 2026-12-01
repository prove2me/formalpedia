-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftLeOfLeOfLtV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:56:13.877629+00:00
-- url     : https://prove2.me/submissions/017767b3-0d98-4e07-81fb-faa5f53adaad

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (a b c : NNReal) (hab : a ≤ b) (hbc : b < c) : a ≤ c := by
  exact le_trans hab (le_of_lt hbc)
