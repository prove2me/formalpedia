-- Prove2me | solution 1 for F128ChebyshevPrismCoronaCore.corona_Q_pivot_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:24:03.203245+00:00
-- url     : https://prove2.me/submissions/191220b0-929f-412e-ad17-08f59766bd74

import Definitions.hex_b9.hex_f2.Def_ChebyshevPrismCoronaSNFCore_911900

open F128ChebyshevPrismCoronaCore

theorem solution (q m : Int) :
    (1 - m * (q + m)) * m + (m - 1) * (m - 1) * (q + m) =
      -(2 * m - 1) * q - m * (2 * m - 2) := by
  have lhs_exp :
      (1 - m * (q + m)) * m + (m - 1) * (m - 1) * (q + m) =
        m - ((m * m) * q + (m * m) * m) + ((m * m - 2 * m + 1) * q + (m * m - 2 * m + 1) * m) := by
    have h1 : (m - 1) * (m - 1) = m * m - 2 * m + 1 := by
      rw [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
      omega
    have h2 : (m * (q + m)) * m = (m * m) * q + (m * m) * m := by
      rw [Int.mul_comm (m * (q + m)) m, ← Int.mul_assoc, Int.mul_add]
    rw [Int.sub_mul, Int.one_mul, h2, h1, Int.mul_add]
  have rhs_exp :
      -(2 * m - 1) * q - m * (2 * m - 2) =
        (-(2 * m * q) + q) - (2 * (m * m) - 2 * m) := by
    have ha : -(2 * m - 1) * q = -(2 * m * q) + q := by
      rw [Int.neg_mul, Int.sub_mul, Int.one_mul]
      omega
    have hb : m * (2 * m - 2) = 2 * (m * m) - 2 * m := by
      rw [Int.mul_sub, ← Int.mul_assoc, Int.mul_comm m 2, Int.mul_assoc]
    rw [ha, hb]
  have p1 : (m * m - 2 * m + 1) * q = (m * m) * q - 2 * m * q + q := by
    rw [Int.add_mul, Int.sub_mul, Int.one_mul]
  have p2 : (m * m - 2 * m + 1) * m = (m * m) * m - 2 * (m * m) + m := by
    rw [Int.add_mul, Int.sub_mul, Int.one_mul]
    have hx : 2 * m * m = 2 * (m * m) := Int.mul_assoc 2 m m
    rw [hx]
  rw [lhs_exp, rhs_exp, p1, p2]
  omega
