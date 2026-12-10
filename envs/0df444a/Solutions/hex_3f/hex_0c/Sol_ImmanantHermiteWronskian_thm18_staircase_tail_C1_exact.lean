-- Prove2me | solution 1 for ImmanantHermiteWronskian.thm18_staircase_tail_C1_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:36:47.610435+00:00
-- url     : https://prove2.me/submissions/6ca64529-f34f-4a29-91e0-356fc7b3f9cd

import Definitions.hex_2c.hex_71.Def_ImmanantHermiteWronskian_8279GG

open ImmanantHermiteWronskian

theorem solution (r v : Nat) :
    tailContentSum r v = -((v : Int) * (2 * (r : Int) + 2 * (v : Int) - 1)) := by
  induction v with
  | zero =>
    dsimp [tailContentSum]
    omega
  | succ k ih =>
    dsimp [tailContentSum]
    rw [ih]
    have hexp : ((k : Int) + 1) * (2 * (r : Int) + 2 * ((k : Int) + 1) - 1) =
        (k : Int) * (2 * (r : Int) + 2 * (k : Int) - 1) + (2 * (r : Int) + 4 * (k : Int) + 1) := by
      simp [Int.add_mul, Int.mul_add, Int.mul_sub, Int.one_mul, Int.mul_one]
      omega
    rw [hexp]
    omega
