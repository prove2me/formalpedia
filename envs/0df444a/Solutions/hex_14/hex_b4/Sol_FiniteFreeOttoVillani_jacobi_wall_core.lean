-- Prove2me | solution 1 for FiniteFreeOttoVillani.jacobi_wall_core
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:00:43.513249+00:00
-- url     : https://prove2.me/submissions/a708667f-b78a-450c-9e13-4ec3bf698282

import Theorems.hex_dc.hex_8c.Thm_FiniteFreeOttoVillani_mul_pair_sq

open FiniteFreeOttoVillani

theorem solution (p q S C : Int) :
    (p * p * C + q * q * S) * (S + C) - ((p + q) * (p + q)) * (S * C)
      = (p * C - q * S) * (p * C - q * S) := by
  simp only [Int.mul_add, Int.add_mul, Int.sub_mul, Int.mul_sub]
  have h1 : p * p * C * C = p * C * (p * C) := by
    rw [Int.mul_assoc (p * p) C C, ← mul_pair_sq p C]
  have h2 : q * q * S * S = q * S * (q * S) := by
    rw [Int.mul_assoc (q * q) S S, ← mul_pair_sq q S]
  have h3 : p * p * C * S = p * p * (S * C) := by
    rw [Int.mul_assoc (p * p) C S, Int.mul_comm C S]
  have h4 : q * q * S * C = q * q * (S * C) := by
    rw [Int.mul_assoc (q * q) S C]
  have h5 : p * q * (S * C) = p * C * (q * S) := by
    rw [Int.mul_comm S C, Int.mul_assoc p q (C * S), ← Int.mul_assoc q C S,
        Int.mul_comm q C, Int.mul_assoc C q S, ← Int.mul_assoc p C (q * S)]
  have h6 : q * p * (S * C) = p * C * (q * S) := by
    rw [Int.mul_comm q p, h5]
  have h7 : q * S * (p * C) = p * C * (q * S) := Int.mul_comm (q * S) (p * C)
  rw [h1, h2, h3, h4, h5, h6, h7]
  omega
