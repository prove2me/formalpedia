-- Prove2me | solution 1 for QuantumKineticProofreading.T22_N3_threshold_shift_strict_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:41:13.121938+00:00
-- url     : https://prove2.me/submissions/a47f4106-cdd7-4494-8121-98d2acfdb9fd

import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA
import Theorems.hex_03.hex_de.Thm_QuantumKineticProofreading_int_mul_pos
import Theorems.hex_7c.hex_d3.Thm_QuantumKineticProofreading_mul_lin2
import Theorems.hex_78.hex_21.Thm_QuantumKineticProofreading_mul_quad_lin2

open QuantumKineticProofreading

theorem solution (p q : Int) (hp : 0 < p) (hq : p < q) :
    (p + 4 * q) * (5 * p + 4 * q) * (10 * p + 3 * q) <
    (3 * p + 10 * q) * (4 * p + q) * (4 * p + 5 * q) := by
  have hid : (3 * p + 10 * q) * (4 * p + q) * (4 * p + 5 * q) -
             (p + 4 * q) * (5 * p + 4 * q) * (10 * p + 3 * q) =
             (q - p) * (2 * (p * p) + 25 * (p * q) + 2 * (q * q)) := by
    have hL1 : (3 * p + 10 * q) * (4 * p + 1 * q) = 12 * (p * p) + 43 * (p * q) + 10 * (q * q) := by
      rw [mul_lin2]; rfl
    have hL : (3 * p + 10 * q) * (4 * p + q) * (4 * p + 5 * q) =
        48 * (p * p * p) + 232 * (p * p * q) + 255 * (p * q * q) + 50 * (q * q * q) := by
      have hq1 : (4 * p + q) = (4 * p + 1 * q) := by omega
      rw [hq1, hL1, mul_quad_lin2]; rfl
    have hR1 : (1 * p + 4 * q) * (5 * p + 4 * q) = 5 * (p * p) + 24 * (p * q) + 16 * (q * q) := by
      rw [mul_lin2]; rfl
    have hR : (p + 4 * q) * (5 * p + 4 * q) * (10 * p + 3 * q) =
        50 * (p * p * p) + 255 * (p * p * q) + 232 * (p * q * q) + 48 * (q * q * q) := by
      have hp1 : (p + 4 * q) = (1 * p + 4 * q) := by omega
      rw [hp1, hR1, mul_quad_lin2]; rfl
    have hD : (2 * (p * p) + 25 * (p * q) + 2 * (q * q)) * ((-1) * p + 1 * q) =
        (-2) * (p * p * p) + (-23) * (p * p * q) + 23 * (p * q * q) + 2 * (q * q * q) := by
      rw [mul_quad_lin2]; rfl
    have hD2 : (q - p) * (2 * (p * p) + 25 * (p * q) + 2 * (q * q)) =
        (2 * (p * p) + 25 * (p * q) + 2 * (q * q)) * ((-1) * p + 1 * q) := by
      rw [Int.mul_comm]
      have hqp1 : q - p = (-1) * p + 1 * q := by omega
      rw [hqp1]
    rw [hL, hR, hD2, hD]
    omega
  have hqpos : 0 < q := by omega
  have hqp : 0 < q - p := by omega
  have h1 : 0 < 2 * (p * p) := int_mul_pos (by omega) (int_mul_pos hp hp)
  have h2 : 0 < 25 * (p * q) := int_mul_pos (by omega) (int_mul_pos hp hqpos)
  have h3 : 0 < 2 * (q * q) := int_mul_pos (by omega) (int_mul_pos hqpos hqpos)
  have hpoly : 0 < 2 * (p * p) + 25 * (p * q) + 2 * (q * q) := by omega
  have hpos : 0 < (q - p) * (2 * (p * p) + 25 * (p * q) + 2 * (q * q)) := int_mul_pos hqp hpoly
  omega
