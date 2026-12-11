-- Prove2me | solution 5 for CoadjointFlagSync.sq_mono_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T06:37:13.617363+00:00
-- url     : https://prove2.me/submissions/43b0e299-8e4c-4615-a6a6-76105c84b08b

import Mathlib
import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5
theorem solution {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) : a * a ≤ b * b := by
  exact Int.mul_self_le_mul_self ha hab
