-- Prove2me | solution 1 for IntervalOrderBalance.nested_balance_one_third
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:24:39.87715+00:00
-- url     : https://prove2.me/submissions/7c9dcb89-9e76-4543-ab4a-cac8ea41ed84

import Definitions.hex_99.hex_a6.Def_IntervalOrderBalanceCore_9TT8J0

open IntervalOrderBalance

theorem solution (a0 Pm Pp Sm Sp : Int)
    (ha0 : 0 < a0)
    (hPm : a0 ≤ Pm)
    (hSm : a0 * Sm ≤ Pm * Pm)
    (hSp : Pp * (Pp + a0) ≤ 2 * a0 * Sp)
    (hgap : 3 * (Sp - Sm) ≤ 2 * (Pp + Pm)) :
    Pp + Pm ≤ 3 * Pm := by
  by_cases hgt : 2 * Pm < Pp
  · have hgap_a : 2 * a0 * (3 * (Sp - Sm)) ≤ 2 * a0 * (2 * (Pp + Pm)) :=
      Int.mul_le_mul_of_nonneg_left hgap (by omega)
    have h3Sp : 3 * (Pp * (Pp + a0)) ≤ 3 * (2 * a0 * Sp) :=
      Int.mul_le_mul_of_nonneg_left hSp (by omega)
    have h6Sm : 6 * (a0 * Sm) ≤ 6 * (Pm * Pm) :=
      Int.mul_le_mul_of_nonneg_left hSm (by omega)
    have e1 : 2 * a0 * (3 * (Sp - Sm)) = 3 * (2 * a0 * Sp) - 6 * (a0 * Sm) := by
      simp only [Int.mul_sub, Int.mul_assoc]
      have c1 : a0 * (3 * Sp) = 3 * (a0 * Sp) := by rw [← Int.mul_assoc, Int.mul_comm a0 3, Int.mul_assoc]
      have c2 : a0 * (3 * Sm) = 3 * (a0 * Sm) := by rw [← Int.mul_assoc, Int.mul_comm a0 3, Int.mul_assoc]
      omega
    have e2 : 2 * a0 * (2 * (Pp + Pm)) = 4 * (a0 * Pp) + 4 * (a0 * Pm) := by
      simp only [Int.mul_add, Int.mul_assoc]
      have c1 : a0 * (2 * Pp) = 2 * (a0 * Pp) := by rw [← Int.mul_assoc, Int.mul_comm a0 2, Int.mul_assoc]
      have c2 : a0 * (2 * Pm) = 2 * (a0 * Pm) := by rw [← Int.mul_assoc, Int.mul_comm a0 2, Int.mul_assoc]
      omega
    have e3 : 3 * (Pp * (Pp + a0)) = 3 * (Pp * Pp) + 3 * (a0 * Pp) := by
      rw [Int.mul_add, Int.mul_add, Int.mul_comm Pp a0]
    have hupper : 3 * (Pp * Pp) - (a0 * Pp) ≤ 6 * (Pm * Pm) + 4 * (a0 * Pm) := by omega
    have hprod_pos : 0 < (Pp - 2 * Pm) * (3 * Pp + 6 * Pm - a0) :=
      Int.mul_pos (by omega) (by omega)
    have hdiff_id : (Pp - 2 * Pm) * (3 * Pp + 6 * Pm - a0) =
        (3 * (Pp * Pp) - (a0 * Pp)) - (12 * (Pm * Pm) - 2 * (a0 * Pm)) := by
      simp only [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc]
      have c1 : Pp * (3 * Pp) = 3 * (Pp * Pp) := by rw [← Int.mul_assoc, Int.mul_comm Pp 3, Int.mul_assoc]
      have c2 : Pp * (6 * Pm) = 6 * (Pm * Pp) := by rw [← Int.mul_assoc, Int.mul_comm Pp 6, Int.mul_assoc, Int.mul_comm Pp Pm]
      have c3 : Pm * (3 * Pp) = 3 * (Pm * Pp) := by rw [← Int.mul_assoc, Int.mul_comm Pm 3, Int.mul_assoc]
      have c4 : Pm * (6 * Pm) = 6 * (Pm * Pm) := by rw [← Int.mul_assoc, Int.mul_comm Pm 6, Int.mul_assoc]
      have c5 : Pp * a0 = a0 * Pp := Int.mul_comm Pp a0
      have c6 : Pm * a0 = a0 * Pm := Int.mul_comm Pm a0
      omega
    have hfac : 0 ≤ 6 * (Pm * (Pm - a0)) := Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))
    have hfac_exp : 6 * (Pm * (Pm - a0)) = 6 * (Pm * Pm) - 6 * (a0 * Pm) := by
      rw [Int.mul_sub, Int.mul_sub, Int.mul_comm Pm a0]
    omega
  · omega
