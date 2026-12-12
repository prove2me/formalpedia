-- Prove2me | solution 1 for QuditBH.int_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T14:58:17.832028+00:00
-- url     : https://prove2.me/submissions/d262f201-bdc4-4bf6-83af-9563d47f6f1f

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH
theorem solution (a : Int) : 0 <= a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
