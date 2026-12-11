-- Prove2me | solution 1 for HeisenbergSU3Chasms.sumN_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:01:58.253701+00:00
-- url     : https://prove2.me/submissions/c48e832f-da1e-47b8-a84d-77be50759602

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6

open HeisenbergSU3Chasms

theorem solution (n : Nat) (f g : Nat → Rat) :
    sumN n (fun i => f i + g i) = sumN n f + sumN n g := by
  induction n with
  | zero => simp only [sumN]; grind
  | succ k ih => simp only [sumN, ih]; grind
