-- Prove2me | solution 1 for SchurWeylQmc.greedy_shift_3_to_1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:06:43.706862+00:00
-- url     : https://prove2.me/submissions/1d15b7b2-2e96-42ab-b7f4-3b9000510fed

import Definitions.hex_27.hex_b2.Def_SchurWeylQmc_9VE9T0

open SchurWeylQmc

theorem solution (m1 m2 m3 t : Int) (hm : m1 ≥ m3) (ht : 0 ≤ t) :
    c2_3 m1 m2 m3 ≤ c2_3 (m1 + t) m2 (m3 - t) := by
  have hdiff : c2_3 (m1 + t) m2 (m3 - t) - c2_3 m1 m2 m3
      = 2 * t * (m1 - m3 + t + 2) := by
    unfold c2_3; grind
  have hpos : 0 ≤ 2 * t * (m1 - m3 + t + 2) :=
    Int.mul_nonneg (by omega) (by omega)
  omega
