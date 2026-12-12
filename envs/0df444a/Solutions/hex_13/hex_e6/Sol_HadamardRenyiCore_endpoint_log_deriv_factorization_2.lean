-- Prove2me | solution 2 for HadamardRenyiCore.endpoint_log_deriv_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:03:25.576409+00:00
-- url     : https://prove2.me/submissions/284a8ed9-c98a-4fe0-a61d-4f7fd08c71f7

import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0

open HadamardRenyiCore

theorem solution (s a : Int) :
    a * (s - 1) * s * (s - 1) - (s + 1) * s * (s - 1) - (s - 2) * (s + 1) * (s - 1) =
      ((s - 1) * (s - 1)) * ((a - 2) * s - 2) := by
  have h1 : a * (s - 1) * s * (s - 1) = (a * s) * ((s - 1) * (s - 1)) := by
    calc a * (s - 1) * s * (s - 1)
        = (a * s) * (s - 1) * (s - 1) := by
            rw [Int.mul_assoc a (s - 1) s, Int.mul_comm (s - 1) s, ← Int.mul_assoc a s (s - 1)]
      _ = (a * s) * ((s - 1) * (s - 1)) := Int.mul_assoc _ _ _
  have h2 : (s + 1) * s * (s - 1) + (s - 2) * (s + 1) * (s - 1) =
      (2 * s + 2) * ((s - 1) * (s - 1)) := by
    have c1 : (s + 1) * s * (s - 1) = (s + 1) * (s * (s - 1)) := Int.mul_assoc _ _ _
    have c2 : (s - 2) * (s + 1) * (s - 1) = (s + 1) * ((s - 2) * (s - 1)) := by
      rw [Int.mul_comm (s - 2) (s + 1), Int.mul_assoc]
    rw [c1, c2, ← Int.mul_add]
    have c3 : s * (s - 1) + (s - 2) * (s - 1) = (2 * (s - 1)) * (s - 1) := by
      rw [← Int.add_mul]
      have : s + (s - 2) = 2 * (s - 1) := by omega
      rw [this]
    rw [c3]
    calc (s + 1) * (2 * (s - 1) * (s - 1))
        = ((s + 1) * 2) * ((s - 1) * (s - 1)) := by
            rw [Int.mul_assoc 2 (s - 1) (s - 1), ← Int.mul_assoc (s + 1) 2 ((s - 1) * (s - 1))]
      _ = (2 * s + 2) * ((s - 1) * (s - 1)) := by
            have : (s + 1) * 2 = 2 * s + 2 := by omega
            rw [this]
  have h3 : (a - 2) * s - 2 = a * s - (2 * s + 2) := by
    rw [Int.sub_mul]; omega
  have hR : ((s - 1) * (s - 1)) * ((a - 2) * s - 2) =
      (a * s) * ((s - 1) * (s - 1)) - (2 * s + 2) * ((s - 1) * (s - 1)) := by
    rw [h3, Int.mul_sub, Int.mul_comm ((s - 1) * (s - 1)) (a * s), Int.mul_comm ((s - 1) * (s - 1)) (2 * s + 2)]
  rw [hR]; omega
