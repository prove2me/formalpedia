-- Prove2me | solution 1 for NazarovShcheglovaSharp.T51_two_piece_cauchy_schwarz
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:30:39.258057+00:00
-- url     : https://prove2.me/submissions/da58067a-d60f-4722-b222-80136885d5a4

import Definitions.hex_9e.hex_2a.Def_NazarovShcheglovaSharp_9VGA5B
import Theorems.hex_e9.hex_dd.Thm_NazarovShcheglovaSharp_sq_nonneg

open NazarovShcheglovaSharp

theorem solution (x1 x2 a1 a2 I1 I2 : Int)
    (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (hI1 : 0 ≤ I1) (hI2 : 0 ≤ I2)
    (h1 : x1 * x1 ≤ a1 * I1) (h2 : x2 * x2 ≤ a2 * I2) :
    (x1 + x2) * (x1 + x2) ≤ (a1 + a2) * (I1 + I2) := by
  have _hx1x2 : 0 ≤ x1 * x2 := Int.mul_nonneg hx1 hx2
  have hprod : (2 * (x1 * x2)) * (2 * (x1 * x2)) ≤ (a1 * I2 + a2 * I1) * (a1 * I2 + a2 * I1) := by
    have hmul : (x1 * x1) * (x2 * x2) ≤ (a1 * I1) * (a2 * I2) :=
      Int.mul_le_mul h1 h2 (Int.mul_nonneg hx2 hx2) (Int.mul_nonneg ha1 hI1)
    have h4 : 4 * ((x1 * x1) * (x2 * x2)) ≤ 4 * ((a1 * I1) * (a2 * I2)) :=
      Int.mul_le_mul_of_nonneg_left hmul (by omega)
    have hl : (2 * (x1 * x2)) * (2 * (x1 * x2)) = 4 * ((x1 * x1) * (x2 * x2)) := by
      have : (2 * (x1 * x2)) * (2 * (x1 * x2)) = (2 * 2) * ((x1 * x1) * (x2 * x2)) := by ac_rfl
      rw [this]; rfl
    have hsq : 0 ≤ (a1 * I2 - a2 * I1) * (a1 * I2 - a2 * I1) := sq_nonneg _
    have hamgm : 4 * ((a1 * I1) * (a2 * I2)) ≤ (a1 * I2 + a2 * I1) * (a1 * I2 + a2 * I1) := by
      have d1 : (a1 * I2 + a2 * I1) * (a1 * I2 + a2 * I1) -
                (a1 * I2 - a2 * I1) * (a1 * I2 - a2 * I1) =
                4 * ((a1 * I2) * (a2 * I1)) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have hc : (a2 * I1) * (a1 * I2) = (a1 * I2) * (a2 * I1) := by ac_rfl
        omega
      have hc2 : (a1 * I2) * (a2 * I1) = (a1 * I1) * (a2 * I2) := by ac_rfl
      omega
    omega
  have hv : 0 ≤ a1 * I2 + a2 * I1 := Int.add_nonneg (Int.mul_nonneg ha1 hI2) (Int.mul_nonneg ha2 hI1)
  have hcross : 2 * (x1 * x2) ≤ a1 * I2 + a2 * I1 := by
    if hle : 2 * (x1 * x2) ≤ a1 * I2 + a2 * I1 then
      exact hle
    else
      have hgt : a1 * I2 + a2 * I1 < 2 * (x1 * x2) := by omega
      have s1 : (a1 * I2 + a2 * I1) * (a1 * I2 + a2 * I1) ≤ (a1 * I2 + a2 * I1) * (2 * (x1 * x2)) :=
        Int.mul_le_mul_of_nonneg_left (by omega) hv
      have s2 : (a1 * I2 + a2 * I1) * (2 * (x1 * x2)) < (2 * (x1 * x2)) * (2 * (x1 * x2)) :=
        Int.mul_lt_mul_of_pos_right hgt (by omega)
      omega
  have hlhs : (x1 + x2) * (x1 + x2) = x1 * x1 + 2 * (x1 * x2) + x2 * x2 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have hc : x2 * x1 = x1 * x2 := Int.mul_comm x2 x1
    omega
  have hrhs : (a1 + a2) * (I1 + I2) = a1 * I1 + a1 * I2 + a2 * I1 + a2 * I2 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  omega
