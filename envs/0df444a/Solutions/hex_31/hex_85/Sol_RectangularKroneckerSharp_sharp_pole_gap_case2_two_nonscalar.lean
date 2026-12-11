-- Prove2me | solution 1 for RectangularKroneckerSharp.sharp_pole_gap_case2_two_nonscalar
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:58:47.276907+00:00
-- url     : https://prove2.me/submissions/bdda2f65-b346-4b87-bbc2-83492fbc215d

import Theorems.hex_4e.hex_cd.Thm_RectangularKroneckerSharp_sq_sub_int

open RectangularKroneckerSharp

theorem solution (m A B dimV : Int) (hm : m ≥ 4)
    (hV : 2 * dimV ≤ m * (A + B))
    (hA : A ≤ m * m - 2 * (m - 1)) (hB : B ≤ m * m - 2 * (m - 1)) :
    (m * (m * m) - 3 * (m * m) + 3) - (dimV - (A + B + m * m - 3)) ≥
    2 * ((m - 2) * (m - 1)) ∧
    2 * ((m - 2) * (m - 1)) > m * m - 2 * m + 2 := by
  have h2gap : 2 * ((m * (m * m) - 3 * (m * m) + 3) - (dimV - (A + B + m * m - 3))) ≥
      (m - 2) * (2 * (m * m) - (A + B)) := by
    have he : (m - 2) * (2 * (m * m) - (A + B)) =
        2 * (m * (m * m)) - 4 * (m * m) - m * (A + B) + 2 * (A + B) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have e1 : m * (2 * (m * m)) = 2 * (m * (m * m)) := by
        rw [Int.mul_comm m (2 * (m * m)), Int.mul_assoc 2 (m * m) m, Int.mul_comm (m * m) m]
      have e2 : 2 * (2 * (m * m)) = 4 * (m * m) := by rw [← Int.mul_assoc]; rfl
      rw [e1, e2]; omega
    omega
  have hdiff : 2 * (m * m) - (A + B) ≥ 4 * (m - 1) := by omega
  have hmul : (m - 2) * (2 * (m * m) - (A + B)) ≥ (m - 2) * (4 * (m - 1)) :=
    Int.mul_le_mul_of_nonneg_left hdiff (by omega)
  have hswap : (m - 2) * (4 * (m - 1)) = 4 * ((m - 2) * (m - 1)) := by
    rw [← Int.mul_assoc, Int.mul_comm (m - 2) 4, Int.mul_assoc]
  have hstrict : 2 * ((m - 2) * (m - 1)) > m * m - 2 * m + 2 := by
    have he2 : (m - 2) * (m - 1) = m * m - 3 * m + 2 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_one]; omega
    have hsq : (m - 2) * (m - 2) = m * m - 4 * m + 4 := by
      have := sq_sub_int m 2; omega
    have hge4 : (m - 2) * (m - 2) ≥ 2 * 2 := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
    omega
  exact ⟨by omega, hstrict⟩
