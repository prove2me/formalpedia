-- Prove2me | solution 1 for BohrBochnerOpticalBloch.thm27_KN_universal_slope_values
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T04:39:42.563759+00:00
-- url     : https://prove2.me/submissions/273045e3-c219-45f5-b5f2-aa8f799a609a

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

theorem solution :
    let num (N : Int) := N * N + 2
    let den (N : Int) := 2 * N * N * (N + 1)
    (num 2 * 4 = den 2 * 1) /\
    (num 3 * 72 = den 3 * 11) /\
    (num 4 * 80 = den 4 * 9) /\
    (num 5 * 100 = den 5 * 9) := by
  intro num den
  simp only [num, den]
  norm_num
