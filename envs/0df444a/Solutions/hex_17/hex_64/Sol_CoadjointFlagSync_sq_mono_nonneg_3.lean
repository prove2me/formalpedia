-- Prove2me | solution 3 for CoadjointFlagSync.sq_mono_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T05:51:16.502609+00:00
-- url     : https://prove2.me/submissions/37d236bc-d881-4aba-8cc8-9cf4de4cc357

import Mathlib.Tactic
import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5
theorem solution {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) : a * a ≤ b * b := by nlinarith
