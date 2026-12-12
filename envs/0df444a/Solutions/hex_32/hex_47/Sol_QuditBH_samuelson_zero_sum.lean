-- Prove2me | solution 1 for QuditBH.samuelson_zero_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:03:53.078809+00:00
-- url     : https://prove2.me/submissions/d180663c-0c64-461c-977e-57a5eea87880

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3
import Theorems.hex_34.hex_af.Thm_QuditBH_int_cauchy_schwarz

open QuditBH

theorem solution (x : Int) (xs : List Int) (hzero : x + listSum xs = 0) :
    ((xs.length : Int) + 1) * (x * x) <= (xs.length : Int) * (x * x + listSumSq xs) := by
  have hcs := int_cauchy_schwarz xs
  have hneg : listSum xs = -x := by omega
  rw [hneg] at hcs
  have hsq : (-x) * (-x) = x * x := by
    rw [Int.neg_mul_neg]
  rw [hsq] at hcs
  have hlhs : ((xs.length : Int) + 1) * (x * x) = (xs.length : Int) * (x * x) + x * x := by
    rw [Int.add_mul, Int.one_mul]
  have hrhs : (xs.length : Int) * (x * x + listSumSq xs) =
      (xs.length : Int) * (x * x) + (xs.length : Int) * listSumSq xs := by
    rw [Int.mul_add]
  rw [hlhs, hrhs]
  omega
