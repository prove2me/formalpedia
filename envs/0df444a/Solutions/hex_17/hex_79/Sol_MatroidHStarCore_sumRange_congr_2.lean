-- Prove2me | solution 2 for MatroidHStarCore.sumRange_congr
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:36:40.580453+00:00
-- url     : https://prove2.me/submissions/c57cbf0d-5b1a-4b22-bb97-4044c9f5930d

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem solution (n : Nat) (f g : Nat → Int) (h : ∀ i < n, f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]
