-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.suffixShiftAddV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T05:46:03.242247+00:00
-- url     : https://prove2.me/submissions/1f5a300e-344a-4dc4-8d1b-6acef708e257

import Mathlib
set_option autoImplicit false
theorem solution
    (j i : Nat) : j + 1 + i = j + (1 + i) := by
  omega
