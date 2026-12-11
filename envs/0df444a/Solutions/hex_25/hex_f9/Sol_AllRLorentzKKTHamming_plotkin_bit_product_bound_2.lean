-- Prove2me | solution 2 for AllRLorentzKKTHamming.plotkin_bit_product_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:48:45.390062+00:00
-- url     : https://prove2.me/submissions/1d992708-f2a4-4360-8342-fb307dfe8316

import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT
import Theorems.hex_55.hex_44.Thm_AllRLorentzKKTHamming_int_add_sq
import Theorems.hex_7f.hex_d8.Thm_AllRLorentzKKTHamming_int_mul4
import Theorems.hex_ba.hex_fe.Thm_AllRLorentzKKTHamming_int_sq_nonneg
import Theorems.hex_6d.hex_61.Thm_AllRLorentzKKTHamming_int_sub_sq

open AllRLorentzKKTHamming

theorem solution (t a b : Int) (hab : a + b = 2 * t + 1) :
    4 * (a * b) ≤ 4 * (t * (t + 1)) := by
  have hid : (a - b) * (a - b) = (a + b) * (a + b) - 4 * (a * b) := by
    rw [int_add_sq, int_sub_sq]; omega
  have hsq : 0 ≤ (a - b) * (a - b) := int_sq_nonneg (a - b)
  have h1 : (a + b) * (a + b) = 4 * (t * (t + 1)) + 1 := by
    rw [hab, int_add_sq]
    have c : (2 * t) * (2 * t) = 4 * (t * t) := by rw [int_mul4 2 t 2 t]; omega
    rw [Int.mul_add, Int.mul_one, Int.mul_add]
    omega
  -- Notice a - b is odd since a + b = 2t + 1, so (a - b)^2 >= 1!
  have hodd : 1 ≤ (a - b) * (a - b) := by
    have hne : a - b ≠ 0 := by omega
    cases Int.le_total 0 (a - b) with
    | inl h =>
      have hpos : 1 ≤ a - b := by omega
      exact Int.mul_le_mul hpos hpos (by decide) (by omega)
    | inr h =>
      have hneg : 1 ≤ -(a - b) := by omega
      have hm := Int.mul_le_mul hneg hneg (by decide) (by omega)
      rw [Int.neg_mul_neg] at hm
      exact hm
  omega
