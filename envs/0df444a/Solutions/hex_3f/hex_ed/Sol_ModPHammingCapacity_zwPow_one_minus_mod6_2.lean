-- Prove2me | solution 2 for ModPHammingCapacity.zwPow_one_minus_mod6
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:58:08.63602+00:00
-- url     : https://prove2.me/submissions/1213ca0e-aeb3-4ece-b8a5-0558d23e24f2

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH
import Theorems.hex_27.hex_34.Thm_ModPHammingCapacity_zwPow_one_minus_step6

open ModPHammingCapacity

theorem solution (q r : Nat) :
    zwPow (1, -1) (6 * q + r) =
    ((-27 : Int) ^ q * (zwPow (1, -1) r).1, (-27 : Int) ^ q * (zwPow (1, -1) r).2) := by
  induction q with
  | zero => simp
  | succ q ih =>
      have h : 6 * (q + 1) + r = (6 * q + r) + 6 := by omega
      rw [h, zwPow_one_minus_step6, ih, Int.pow_succ]
      apply Prod.ext
      · dsimp only; rw [Int.mul_comm ((-27 : Int) ^ q) (-27), Int.mul_assoc]
      · dsimp only; rw [Int.mul_comm ((-27 : Int) ^ q) (-27), Int.mul_assoc]
