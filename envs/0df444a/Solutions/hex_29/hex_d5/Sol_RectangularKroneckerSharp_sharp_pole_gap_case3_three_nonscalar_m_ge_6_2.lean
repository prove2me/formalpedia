-- Prove2me | solution 2 for RectangularKroneckerSharp.sharp_pole_gap_case3_three_nonscalar_m_ge_6
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:59:03.868965+00:00
-- url     : https://prove2.me/submissions/e922043f-dbcb-4497-8f3e-a1058646a9d4

import Theorems.hex_4e.hex_cd.Thm_RectangularKroneckerSharp_sq_sub_int
import Theorems.hex_69.hex_fd.Thm_RectangularKroneckerSharp_universal_pole_gap_cleared

open RectangularKroneckerSharp

theorem solution (m A B C dimV : Int) (hm : m ≥ 6)
    (hcs : 3 * dimV ≤ m * (A + B + C))
    (hA : A ≤ m * m - 2 * (m - 1))
    (hB : B ≤ m * m - 2 * (m - 1))
    (hC : C ≤ m * m - 2 * (m - 1)) :
    (m * (m * m) - 3 * (m * m) + 3) - (dimV - (A + B + C - 3)) ≥
    2 * ((m - 3) * (m - 1)) ∧
    2 * ((m - 3) * (m - 1)) > m * m - 2 * m + 2 := by
  have hgap := universal_pole_gap_cleared m A B C dimV hcs
  have hdiff : 3 * (m * m) - (A + B + C) ≥ 6 * (m - 1) := by omega
  have hmul : (m - 3) * (3 * (m * m) - (A + B + C)) ≥ (m - 3) * (6 * (m - 1)) :=
    Int.mul_le_mul_of_nonneg_left hdiff (by omega)
  have hswap : (m - 3) * (6 * (m - 1)) = 6 * ((m - 3) * (m - 1)) := by
    rw [← Int.mul_assoc, Int.mul_comm (m - 3) 6, Int.mul_assoc]
  have hstrict : 2 * ((m - 3) * (m - 1)) > m * m - 2 * m + 2 := by
    have he : (m - 3) * (m - 1) = m * m - 4 * m + 3 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_one]; omega
    have hsq : (m - 3) * (m - 3) = m * m - 6 * m + 9 := by
      have := sq_sub_int m 3; omega
    have hge9 : (m - 3) * (m - 3) ≥ 3 * 3 := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
    omega
  exact ⟨by omega, hstrict⟩
