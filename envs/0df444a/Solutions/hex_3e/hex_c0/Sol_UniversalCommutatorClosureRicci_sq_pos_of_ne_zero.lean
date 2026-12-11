-- Prove2me | solution 1 for UniversalCommutatorClosureRicci.sq_pos_of_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:30:05.855068+00:00
-- url     : https://prove2.me/submissions/27425b45-be37-4408-89c4-7a7b2fb2220d

import Definitions.hex_8f.hex_af.Def_UniversalCommutatorClosureRicci_8MPV18

open UniversalCommutatorClosureRicci

theorem solution (a : Int) (hne : a ≠ 0) : 0 < a * a := by
  cases Int.le_total 0 a with
  | inl h => exact Int.mul_pos (by omega) (by omega)
  | inr h =>
    have hpos : 0 < (-a) * (-a) := Int.mul_pos (by omega) (by omega)
    have heq : a * a = (-a) * (-a) := by grind
    omega
