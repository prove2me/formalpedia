-- Prove2me | solution 2 for CoadjointFlagSync.sq_mono_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T05:24:16.894184+00:00
-- url     : https://prove2.me/submissions/95ef9ab9-5f24-4764-96fa-02ad98136f4f

import Mathlib
import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5

theorem solution {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) : a * a ≤ b * b := by
  nlinarith
