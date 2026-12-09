-- Prove2me | solution 1 for MagneticBrouwerK43.thm2_quartic_young_sos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:19:39.228569+00:00
-- url     : https://prove2.me/submissions/b426b978-841a-48aa-a58c-d03dea812254

import Theorems.hex_05.hex_d2.Thm_MagneticBrouwerK43_sq_nonneg_int

open MagneticBrouwerK43

theorem solution (x a : Int) :
    (x * x * x * x - 4 * (a * a * a) * x + 3 * (a * a * a * a) =
      (x - a) * (x - a) * ((x + a) * (x + a) + 2 * (a * a))) ∧
    (0 ≤ x * x * x * x - 4 * (a * a * a) * x + 3 * (a * a * a * a)) := by
  have hid : x * x * x * x - 4 * (a * a * a) * x + 3 * (a * a * a * a) =
      (x - a) * (x - a) * ((x + a) * (x + a) + 2 * (a * a)) := by
    have hsq1 : (x - a) * (x - a) = x * x - 2 * (a * x) + a * a := by
      simp only [Int.sub_mul, Int.mul_sub]
      have : x * a = a * x := Int.mul_comm x a; omega
    have hsq2 : (x + a) * (x + a) + 2 * (a * a) = x * x + 2 * (a * x) + 3 * (a * a) := by
      simp only [Int.add_mul, Int.mul_add]
      have : x * a = a * x := Int.mul_comm x a; omega
    rw [hsq1, hsq2]
    simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_assoc]
    have e1 : x * (x * (2 * (a * x))) = 2 * (a * (x * (x * x))) := by
      rw [Int.mul_left_comm x 2, Int.mul_left_comm x 2, Int.mul_left_comm x a, Int.mul_left_comm x a]
    have e2 : x * (x * (3 * (a * a))) = 3 * (a * (a * (x * x))) := by
      rw [Int.mul_left_comm x 3, Int.mul_left_comm x 3, Int.mul_left_comm x a, Int.mul_left_comm x a,
          Int.mul_comm x a, Int.mul_left_comm x a]
    have e3 : a * (x * (2 * (a * x))) = 2 * (a * (a * (x * x))) := by
      rw [Int.mul_left_comm x 2, Int.mul_left_comm a 2, Int.mul_left_comm x a]
    have e4 : a * (x * (3 * (a * a))) = 3 * (a * (a * (a * x))) := by
      rw [Int.mul_left_comm x 3, Int.mul_left_comm a 3, Int.mul_left_comm x a, Int.mul_comm x a]
    have e5 : a * (a * (2 * (a * x))) = 2 * (a * (a * (a * x))) := by
      rw [Int.mul_left_comm a 2, Int.mul_left_comm a 2]
    have e6 : a * (a * (3 * (a * a))) = 3 * (a * (a * (a * a))) := by
      rw [Int.mul_left_comm a 3, Int.mul_left_comm a 3]
    omega
  have hnn : 0 ≤ x * x * x * x - 4 * (a * a * a) * x + 3 * (a * a * a * a) := by
    rw [hid]
    have s1 := sq_nonneg_int (x - a)
    have s2 := sq_nonneg_int (x + a)
    have s3 := sq_nonneg_int a
    exact Int.mul_nonneg s1 (by omega)
  exact ⟨hid, hnn⟩
