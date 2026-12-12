-- Prove2me | solution 2 for ModPHammingCapacity.zwPow_one_minus_step6
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:57:51.899912+00:00
-- url     : https://prove2.me/submissions/fc3b89a8-f10e-42d0-8eb5-9bdb72d23908

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH
import Theorems.hex_0e.hex_ef.Thm_ModPHammingCapacity_zwMul_scalar_left

open ModPHammingCapacity

theorem solution (k : Nat) :
    zwPow (1, -1) (k + 6) =
    ((-27 : Int) * (zwPow (1, -1) k).1, (-27 : Int) * (zwPow (1, -1) k).2) := by
  induction k with
  | zero => decide
  | succ k ih =>
      have h : k + 1 + 6 = (k + 6) + 1 := by omega
      rw [h, zwPow, ih, zwMul_scalar_left]
      rfl
