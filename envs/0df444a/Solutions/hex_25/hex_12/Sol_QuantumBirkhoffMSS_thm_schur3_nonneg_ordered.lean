-- Prove2me | solution 1 for QuantumBirkhoffMSS.thm_schur3_nonneg_ordered
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:37:44.561963+00:00
-- url     : https://prove2.me/submissions/ae853efb-b0ea-4b40-be7d-a5e1ed236eb7

import Definitions.hex_90.hex_f2.Def_QuantumBirkhoffMSS_8KFVAJ
import Theorems.hex_04.hex_a8.Thm_QuantumBirkhoffMSS_int_sq_nonneg

open QuantumBirkhoffMSS

theorem solution (a b c : Int) (hab : b ≤ a) (hbc : c ≤ b) (hc : 0 ≤ c) :
    0 ≤ a * (a - b) * (a - c) + b * (b - c) * (b - a) + c * (c - a) * (c - b) := by
  have hid :
      a * (a - b) * (a - c) + b * (b - c) * (b - a) + c * (c - a) * (c - b) =
      (a - b) * (a - b) * (a + b - c) + c * (a - c) * (b - c) := by
    have h1 : a * (a - b) * (a - c) + b * (b - c) * (b - a) =
        (a - b) * (a * (a - c) - b * (b - c)) := by
      have p1 : a * (a - b) * (a - c) = (a - b) * (a * (a - c)) := by
        rw [Int.mul_comm a (a - b), Int.mul_assoc]
      have p2 : b * (b - c) * (b - a) = -((a - b) * (b * (b - c))) := by
        have hba : b - a = -(a - b) := by omega
        rw [hba, Int.mul_neg, Int.mul_comm (b * (b - c)) (a - b)]
      rw [p1, p2, Int.mul_sub (a - b) (a * (a - c)) (b * (b - c))]; omega
    have h2 : a * (a - c) - b * (b - c) = (a - b) * (a + b - c) := by
      have eL : a * (a - c) - b * (b - c) = a * a - a * c - b * b + b * c := by
        rw [Int.mul_sub, Int.mul_sub]; omega
      have eR : (a - b) * (a + b - c) = a * a - a * c - b * b + b * c := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_add, Int.mul_comm b a]
        omega
      rw [eL, eR]
    have h3 : c * (c - a) * (c - b) = c * (a - c) * (b - c) := by
      have hca : c - a = -(a - c) := by omega
      have hcb : c - b = -(b - c) := by omega
      rw [hca, hcb, Int.mul_neg, Int.mul_neg, Int.neg_mul, Int.neg_neg]
    rw [h1, h2, h3, ← Int.mul_assoc (a - b) (a - b) (a + b - c)]
  rw [hid]
  have ht1 : 0 ≤ (a - b) * (a - b) * (a + b - c) :=
    Int.mul_nonneg (int_sq_nonneg (a - b)) (by omega)
  have ht2 : 0 ≤ c * (a - c) * (b - c) :=
    Int.mul_nonneg (Int.mul_nonneg hc (by omega)) (by omega)
  omega
