-- Prove2me | solution 6 for CoadjointFlagSync.sq_mono_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T06:47:21.896596+00:00
-- url     : https://prove2.me/submissions/e3c81987-18c9-4403-aa3b-3863b0678c32

import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5

theorem solution {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) : a * a ≤ b * b := by
  have hb : 0 ≤ b := Int.le_trans ha hab
  have h1 : a * a ≤ a * b := Int.mul_le_mul_of_nonneg_left hab ha
  have h2 : a * b ≤ b * b := Int.mul_le_mul_of_nonneg_right hab hb
  exact Int.le_trans h1 h2
