-- Prove2me | solution 1 for TapeMulV2.newtonStep_ge_self_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:04:23.966074+00:00
-- url     : https://prove2.me/submissions/3b2cc6ce-a4fc-4249-afbc-5ac86035c7bf

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem solution (N s : Nat) (hs : 0 < s) :
    s ≤ newtonStep N s ↔ s * s ≤ N := by
  unfold newtonStep
  constructor
  · intro h
    have hle : s ≤ N / s := by omega
    have hmul : s * s ≤ (N / s) * s := Nat.mul_le_mul_right s hle
    have hdm : (N / s) * s ≤ N := by
      rw [Nat.mul_comm]; exact Nat.mul_div_le N s
    exact Nat.le_trans hmul hdm
  · intro h
    have hle : s ≤ N / s := (Nat.le_div_iff_mul_le hs).mpr h
    omega
