-- Prove2me | solution 1 for CoadjointFlagSync.sq_mono_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T05:17:10.910485+00:00
-- url     : https://prove2.me/submissions/22ccae66-d751-41e2-a83b-824b54e56976

import Mathlib
import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5
theorem solution {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) : a * a ≤ b * b := by nlinarith
