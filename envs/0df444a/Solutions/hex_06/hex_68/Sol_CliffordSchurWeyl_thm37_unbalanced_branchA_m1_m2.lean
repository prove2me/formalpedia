-- Prove2me | solution 1 for CliffordSchurWeyl.thm37_unbalanced_branchA_m1_m2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:36:40.667367+00:00
-- url     : https://prove2.me/submissions/5ea7cb72-947f-4338-ab1b-80f94c01e1a4

import Definitions.hex_b0.hex_a9.Def_CliffordSchurWeyl_99ETTD
import Theorems.hex_c2.hex_82.Thm_CliffordSchurWeyl_mul_add_sq
import Theorems.hex_b2.hex_f8.Thm_CliffordSchurWeyl_mul_cp
import Theorems.hex_86.hex_f4.Thm_CliffordSchurWeyl_mul_sub_sq

open CliffordSchurWeyl

theorem solution (p T q : Int) :
    (15 * (3 * (p * p) + 6 * (T * T) + 4 * ((q - p - T) * (q - p - T))) =
     20 * (q * q) + 6 * ((5 * T + 2 * p - 2 * q) * (5 * T + 2 * p - 2 * q)) +
     (9 * p - 4 * q) * (9 * p - 4 * q)) ∧
    (15 * (p * p + T * T + 2 * ((q - p - T) * (q - p - T))) =
     6 * (q * q) + 5 * ((3 * T + 2 * p - 2 * q) * (3 * T + 2 * p - 2 * q)) +
     (5 * p - 2 * q) * (5 * p - 2 * q)) ∧
    (4 * 8 > 3 * 9 ∧ 2 * 8 > 3 * 5) := by
  refine ⟨?_, ?_, by decide⟩
  · have hqpt : (q - p - T) * (q - p - T) =
        q * q + p * p + T * T - 2 * (p * q) - 2 * (T * q) + 2 * (p * T) := by
      rw [mul_sub_sq (q - p) T, mul_sub_sq q p]
      simp only [Int.sub_mul, Int.mul_sub]
      have c1 : q * p = p * q := Int.mul_comm _ _
      have c2 : q * T = T * q := Int.mul_comm _ _
      rw [c1, c2]; omega
    have h1 : (5 * T + 2 * p - 2 * q) * (5 * T + 2 * p - 2 * q) =
        25 * (T * T) + 4 * (p * p) + 4 * (q * q) + 20 * (p * T) - 20 * (T * q) - 8 * (p * q) := by
      rw [mul_sub_sq (5 * T + 2 * p) (2 * q), mul_add_sq (5 * T) (2 * p)]
      simp only [Int.add_mul, Int.mul_add]
      have a1 : (5 * T) * (5 * T) = 25 * (T * T) := by rw [mul_cp]; rfl
      have a2 : (5 * T) * (2 * p) = 10 * (p * T) := by
        calc (5 * T) * (2 * p) = (5 * 2) * (p * T) := by ac_rfl
          _ = 10 * (p * T) := rfl
      have a3 : (2 * p) * (2 * p) = 4 * (p * p) := by rw [mul_cp]; rfl
      have a4 : (5 * T) * (2 * q) = 10 * (T * q) := by rw [mul_cp]; rfl
      have a5 : (2 * p) * (2 * q) = 4 * (p * q) := by rw [mul_cp]; rfl
      have a6 : (2 * q) * (2 * q) = 4 * (q * q) := by rw [mul_cp]; rfl
      rw [a1, a2, a3, a4, a5, a6]; omega
    have h2 : (9 * p - 4 * q) * (9 * p - 4 * q) = 81 * (p * p) - 72 * (p * q) + 16 * (q * q) := by
      rw [mul_sub_sq (9 * p) (4 * q)]
      have b1 : (9 * p) * (9 * p) = 81 * (p * p) := by rw [mul_cp]; rfl
      have b2 : (9 * p) * (4 * q) = 36 * (p * q) := by rw [mul_cp]; rfl
      have b3 : (4 * q) * (4 * q) = 16 * (q * q) := by rw [mul_cp]; rfl
      rw [b1, b2, b3]; omega
    rw [hqpt, h1, h2]; omega
  · have hqpt : (q - p - T) * (q - p - T) =
        q * q + p * p + T * T - 2 * (p * q) - 2 * (T * q) + 2 * (p * T) := by
      rw [mul_sub_sq (q - p) T, mul_sub_sq q p]
      simp only [Int.sub_mul, Int.mul_sub]
      have c1 : q * p = p * q := Int.mul_comm _ _
      have c2 : q * T = T * q := Int.mul_comm _ _
      rw [c1, c2]; omega
    have h1 : (3 * T + 2 * p - 2 * q) * (3 * T + 2 * p - 2 * q) =
        9 * (T * T) + 4 * (p * p) + 4 * (q * q) + 12 * (p * T) - 12 * (T * q) - 8 * (p * q) := by
      rw [mul_sub_sq (3 * T + 2 * p) (2 * q), mul_add_sq (3 * T) (2 * p)]
      simp only [Int.add_mul, Int.mul_add]
      have a1 : (3 * T) * (3 * T) = 9 * (T * T) := by rw [mul_cp]; rfl
      have a2 : (3 * T) * (2 * p) = 6 * (p * T) := by
        calc (3 * T) * (2 * p) = (3 * 2) * (p * T) := by ac_rfl
          _ = 6 * (p * T) := rfl
      have a3 : (2 * p) * (2 * p) = 4 * (p * p) := by rw [mul_cp]; rfl
      have a4 : (3 * T) * (2 * q) = 6 * (T * q) := by rw [mul_cp]; rfl
      have a5 : (2 * p) * (2 * q) = 4 * (p * q) := by rw [mul_cp]; rfl
      have a6 : (2 * q) * (2 * q) = 4 * (q * q) := by rw [mul_cp]; rfl
      rw [a1, a2, a3, a4, a5, a6]; omega
    have h2 : (5 * p - 2 * q) * (5 * p - 2 * q) = 25 * (p * p) - 20 * (p * q) + 4 * (q * q) := by
      rw [mul_sub_sq (5 * p) (2 * q)]
      have b1 : (5 * p) * (5 * p) = 25 * (p * p) := by rw [mul_cp]; rfl
      have b2 : (5 * p) * (2 * q) = 10 * (p * q) := by rw [mul_cp]; rfl
      have b3 : (2 * q) * (2 * q) = 4 * (q * q) := by rw [mul_cp]; rfl
      rw [b1, b2, b3]; omega
    rw [hqpt, h1, h2]; omega
