-- Prove2me | solution 1 for CliffordSchurWeyl.thm39_unbalanced_branchB_k0_k1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:37:14.332499+00:00
-- url     : https://prove2.me/submissions/77f0ef25-813e-4b68-b96c-e6ae73e78e97

import Definitions.hex_b0.hex_a9.Def_CliffordSchurWeyl_99ETTD
import Theorems.hex_c2.hex_82.Thm_CliffordSchurWeyl_mul_add_sq
import Theorems.hex_b2.hex_f8.Thm_CliffordSchurWeyl_mul_cp
import Theorems.hex_86.hex_f4.Thm_CliffordSchurWeyl_mul_sub_sq

open CliffordSchurWeyl

theorem solution (p q S x : Int) :
    (4 * (3 * (x * x - p * p) + (2 * q - 2 * p - x) * (2 * q - 2 * p - x)) =
     (4 * x - 2 * q + 2 * p) * (4 * x - 2 * q + 2 * p) + 12 * (q * (q - 2 * p))) ∧
    (3 * (2 * (p * p) + S * S + 2 * (x * x) - (2 * p - S) * (2 * p - S) +
          (2 * q - 2 * p - S - x) * (2 * q - 2 * p - S - x)) =
     (3 * x - 2 * q + 2 * p + S) * (3 * x - 2 * q + 2 * p + S) +
     2 * ((S - 2 * q + 5 * p) * (S - 2 * q + 5 * p)) + 24 * (p * (q - 2 * p))) ∧
    (9 * (4 * (p * q) - 8 * (p * p)) - 4 * (q * q) = 4 * ((q - 3 * p) * (6 * p - q))) := by
  refine ⟨?_, ?_, ?_⟩
  · have hA : (2 * q - 2 * p - x) * (2 * q - 2 * p - x) =
        4 * (q * q) + 4 * (p * p) + x * x - 8 * (p * q) - 4 * (q * x) + 4 * (p * x) := by
      rw [mul_sub_sq (2 * q - 2 * p) x, mul_sub_sq (2 * q) (2 * p)]
      simp only [Int.sub_mul, Int.mul_sub]
      have a1 : (2 * q) * (2 * q) = 4 * (q * q) := by rw [mul_cp]; rfl
      have a2 : (2 * q) * (2 * p) = 4 * (p * q) := by
        calc (2 * q) * (2 * p) = (2 * 2) * (p * q) := by ac_rfl
          _ = 4 * (p * q) := rfl
      have a3 : (2 * p) * (2 * p) = 4 * (p * p) := by rw [mul_cp]; rfl
      have a4 : 2 * q * x = 2 * (q * x) := by ac_rfl
      have a5 : 2 * p * x = 2 * (p * x) := by ac_rfl
      rw [a1, a2, a3, a4, a5]; omega
    have hB : (4 * x - 2 * q + 2 * p) * (4 * x - 2 * q + 2 * p) =
        16 * (x * x) + 4 * (q * q) + 4 * (p * p) - 16 * (q * x) + 16 * (p * x) - 8 * (p * q) := by
      rw [mul_add_sq (4 * x - 2 * q) (2 * p), mul_sub_sq (4 * x) (2 * q)]
      simp only [Int.sub_mul, Int.mul_sub]
      have a1 : (4 * x) * (4 * x) = 16 * (x * x) := by rw [mul_cp]; rfl
      have a2 : (4 * x) * (2 * q) = 8 * (q * x) := by
        calc (4 * x) * (2 * q) = (4 * 2) * (q * x) := by ac_rfl
          _ = 8 * (q * x) := rfl
      have a3 : (2 * q) * (2 * q) = 4 * (q * q) := by rw [mul_cp]; rfl
      have a4 : (4 * x) * (2 * p) = 8 * (p * x) := by
        calc (4 * x) * (2 * p) = (4 * 2) * (p * x) := by ac_rfl
          _ = 8 * (p * x) := rfl
      have a5 : (2 * q) * (2 * p) = 4 * (p * q) := by
        calc (2 * q) * (2 * p) = (2 * 2) * (p * q) := by ac_rfl
          _ = 4 * (p * q) := rfl
      have a6 : (2 * p) * (2 * p) = 4 * (p * p) := by rw [mul_cp]; rfl
      rw [a1, a2, a3, a4, a5, a6]; omega
    have hC : q * (q - 2 * p) = q * q - 2 * (p * q) := by
      rw [Int.mul_sub]
      have c1 : q * (2 * p) = 2 * (p * q) := by ac_rfl
      rw [c1]
    rw [hA, hB, hC]; omega
  · have hP : (2 * p - S) * (2 * p - S) = 4 * (p * p) - 4 * (p * S) + S * S := by
      rw [mul_sub_sq (2 * p) S]
      have a1 : (2 * p) * (2 * p) = 4 * (p * p) := by rw [mul_cp]; rfl
      have a2 : 2 * ((2 * p) * S) = 4 * (p * S) := by
        calc 2 * ((2 * p) * S) = (2 * 2) * (p * S) := by ac_rfl
          _ = 4 * (p * S) := rfl
      rw [a1, a2]
    have hL : (2 * q - 2 * p - S - x) * (2 * q - 2 * p - S - x) =
        4 * (q * q) + 4 * (p * p) + S * S + x * x - 8 * (p * q) - 4 * (q * S) - 4 * (q * x) +
        4 * (p * S) + 4 * (p * x) + 2 * (S * x) := by
      rw [mul_sub_sq (2 * q - 2 * p - S) x, mul_sub_sq (2 * q - 2 * p) S, mul_sub_sq (2 * q) (2 * p)]
      simp only [Int.sub_mul, Int.mul_sub]
      have a1 : (2 * q) * (2 * q) = 4 * (q * q) := by rw [mul_cp]; rfl
      have a2 : (2 * q) * (2 * p) = 4 * (p * q) := by
        calc (2 * q) * (2 * p) = (2 * 2) * (p * q) := by ac_rfl
          _ = 4 * (p * q) := rfl
      have a3 : (2 * p) * (2 * p) = 4 * (p * p) := by rw [mul_cp]; rfl
      have a4 : 2 * q * S = 2 * (q * S) := by ac_rfl
      have a5 : 2 * p * S = 2 * (p * S) := by ac_rfl
      have a6 : 2 * q * x = 2 * (q * x) := by ac_rfl
      have a7 : 2 * p * x = 2 * (p * x) := by ac_rfl
      rw [a1, a2, a3, a4, a5, a6, a7]; omega
    have hR1 : (3 * x - 2 * q + 2 * p + S) * (3 * x - 2 * q + 2 * p + S) =
        9 * (x * x) + 4 * (q * q) + 4 * (p * p) + S * S - 12 * (q * x) + 12 * (p * x) +
        6 * (S * x) - 8 * (p * q) - 4 * (q * S) + 4 * (p * S) := by
      rw [mul_add_sq (3 * x - 2 * q + 2 * p) S, mul_add_sq (3 * x - 2 * q) (2 * p),
          mul_sub_sq (3 * x) (2 * q)]
      simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub]
      have a1 : (3 * x) * (3 * x) = 9 * (x * x) := by rw [mul_cp]; rfl
      have a2 : (3 * x) * (2 * q) = 6 * (q * x) := by
        calc (3 * x) * (2 * q) = (3 * 2) * (q * x) := by ac_rfl
          _ = 6 * (q * x) := rfl
      have a3 : (2 * q) * (2 * q) = 4 * (q * q) := by rw [mul_cp]; rfl
      have a4 : (3 * x) * (2 * p) = 6 * (p * x) := by
        calc (3 * x) * (2 * p) = (3 * 2) * (p * x) := by ac_rfl
          _ = 6 * (p * x) := rfl
      have a5 : (2 * q) * (2 * p) = 4 * (p * q) := by
        calc (2 * q) * (2 * p) = (2 * 2) * (p * q) := by ac_rfl
          _ = 4 * (p * q) := rfl
      have a6 : (2 * p) * (2 * p) = 4 * (p * p) := by rw [mul_cp]; rfl
      have a7 : 3 * x * S = 3 * (S * x) := by ac_rfl
      have a8 : 2 * q * S = 2 * (q * S) := by ac_rfl
      have a9 : 2 * p * S = 2 * (p * S) := by ac_rfl
      rw [a1, a2, a3, a4, a5, a6, a7, a8, a9]; omega
    have hR2 : (S - 2 * q + 5 * p) * (S - 2 * q + 5 * p) =
        S * S + 4 * (q * q) + 25 * (p * p) - 4 * (q * S) + 10 * (p * S) - 20 * (p * q) := by
      rw [mul_add_sq (S - 2 * q) (5 * p), mul_sub_sq S (2 * q)]
      simp only [Int.sub_mul, Int.mul_sub]
      have a1 : S * (2 * q) = 2 * (q * S) := by ac_rfl
      have a2 : (2 * q) * (2 * q) = 4 * (q * q) := by rw [mul_cp]; rfl
      have a3 : S * (5 * p) = 5 * (p * S) := by ac_rfl
      have a4 : (2 * q) * (5 * p) = 10 * (p * q) := by
        calc (2 * q) * (5 * p) = (2 * 5) * (p * q) := by ac_rfl
          _ = 10 * (p * q) := rfl
      have a5 : (5 * p) * (5 * p) = 25 * (p * p) := by rw [mul_cp]; rfl
      rw [a1, a2, a3, a4, a5]; omega
    have hR3 : p * (q - 2 * p) = p * q - 2 * (p * p) := by
      rw [Int.mul_sub]
      have c1 : p * (2 * p) = 2 * (p * p) := by ac_rfl
      rw [c1]
    rw [hP, hL, hR1, hR2, hR3]; omega
  · simp only [Int.sub_mul, Int.mul_sub]
    have c1 : q * (6 * p) = 6 * (p * q) := by ac_rfl
    have c2 : (3 * p) * (6 * p) = 18 * (p * p) := by rw [mul_cp]; rfl
    have c3 : (3 * p) * q = 3 * (p * q) := by ac_rfl
    rw [c1, c2, c3]; omega
