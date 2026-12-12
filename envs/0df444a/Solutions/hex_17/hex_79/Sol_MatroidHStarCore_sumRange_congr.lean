-- Prove2me | solution 1 for MatroidHStarCore.sumRange_congr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:35:12.496174+00:00
-- url     : https://prove2.me/submissions/d838b8b5-b216-44cd-90bb-70c7e13ad097

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore
theorem solution (n : Nat) (f g : Nat → Int) (h : ∀ i < n, f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]
