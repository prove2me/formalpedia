-- Prove2me | solution 1 for DistanceLaplacianCritical.hamming_q_exponent_balance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:08:57.684965+00:00
-- url     : https://prove2.me/submissions/816e26c8-3ad5-4986-8105-e9f6c91dcb9b

import Definitions.hex_0d.hex_05.Def_DistanceLaplacianCriticalCore_9QWB4V

open DistanceLaplacianCritical

theorem solution (d q : Nat) (hd : 3 ≤ d) (hq : 2 ≤ q)
    (hbound : 2 * d * (q - 1) + 2 ≤ q ^ d) :
    (d - 2) + 1 + (d - 1) * (q ^ d - 2 * d * (q - 1) - 2)
      + (2 * d - 3) * d + (2 * d - 2) * (d * (q - 2)) + d
    = (d - 1) * (q ^ d - 1) := by
  have hqd : q ^ d - 1 = (q ^ d - 2 * d * (q - 1) - 2) + 2 * d * (q - 1) + 1 := by omega
  rw [hqd]
  have hq2 : q - 1 = (q - 2) + 1 := by omega
  have hstep : 2 * d * (q - 1) = 2 * (d * (q - 2)) + 2 * d := by
    rw [hq2, Nat.mul_add, Nat.mul_one, Nat.two_mul, Nat.add_mul]
    omega
  rw [hstep]
  have h2d2 : 2 * d - 2 = 2 * (d - 1) := by omega
  have h2d3 : (2 * d - 3) * d + d = 2 * (d - 1) * d := by
    have ha : (2 * d - 3) * d + 1 * d = ((2 * d - 3) + 1) * d := (Nat.add_mul _ _ _).symm
    have hb : (2 * d - 3) + 1 = 2 * (d - 1) := by omega
    rw [Nat.one_mul] at ha
    rw [ha, hb]
  have hleft_d : (d - 2) + 1 = d - 1 := by omega
  have hrhs : (d - 1) * ((q ^ d - (2 * (d * (q - 2)) + 2 * d) - 2) + (2 * (d * (q - 2)) + 2 * d) + 1) =
      (d - 1) * (q ^ d - (2 * (d * (q - 2)) + 2 * d) - 2)
        + 2 * (d - 1) * (d * (q - 2)) + 2 * (d - 1) * d + (d - 1) := by
    simp only [Nat.mul_add, Nat.mul_one]
    have hx : (d - 1) * (2 * (d * (q - 2))) = 2 * (d - 1) * (d * (q - 2)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (d - 1) 2]
    have hy : (d - 1) * (2 * d) = 2 * (d - 1) * d := by
      rw [← Nat.mul_assoc, Nat.mul_comm (d - 1) 2]
    omega
  rw [hrhs, h2d2]
  omega
