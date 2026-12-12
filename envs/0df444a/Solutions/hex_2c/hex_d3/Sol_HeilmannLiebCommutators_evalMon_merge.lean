-- Prove2me | solution 1 for HeilmannLiebCommutators.evalMon_merge
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:05:39.911512+00:00
-- url     : https://prove2.me/submissions/d86cc807-b7b9-4571-a0f0-48a4a21c8bdd

import Definitions.hex_15.hex_74.Def_HeilmannLiebCommutators_991A0V
import Theorems.hex_93.hex_7b.Thm_HeilmannLiebCommutators_evalMon_insertVar

open HeilmannLiebCommutators

theorem solution (env : Nat → Int) (xs ys : List Nat) :
    evalMon env (mergeMon xs ys) = evalMon env xs * evalMon env ys := by
  induction xs with
  | nil => simp [mergeMon, evalMon]
  | cons x xs ih =>
    simp only [mergeMon, evalMon_insertVar, evalMon, ih, Int.mul_assoc]
