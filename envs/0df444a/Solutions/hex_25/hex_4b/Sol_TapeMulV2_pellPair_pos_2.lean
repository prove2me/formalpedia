-- Prove2me | solution 2 for TapeMulV2.pellPair_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:47:22.53207+00:00
-- url     : https://prove2.me/submissions/687590ed-b9c0-4317-b7a6-f933575609ad

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem solution (j : Nat) : (pellPair j).2 ≤ (pellPair j).1 ∧ 1 ≤ (pellPair j).2 := by
  induction j with
  | zero => decide
  | succ j ih =>
      simp only [pellPair]
      omega
