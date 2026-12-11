-- Prove2me | solution 1 for Airr_9EWV0P.Width3TowardsThird.thm47_rge4_c0_before_b0_exact_third
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:35:21.532902+00:00
-- url     : https://prove2.me/submissions/21cb4a7c-5d1e-45df-a298-e1d00987f9c8

import Definitions.hex_57.hex_63.Def_Width3TowardsThird_9EWV0P

open Airr_9EWV0P.Width3TowardsThird Airr_9EWV0P.Width3TowardsThird.Q Airr_9EWV0P Width3TowardsThird Q

theorem solution (n D : Int)
    (hD : 0 < D) (hn0 : 0 ≤ n) (hn3 : 3 * n ≤ D) :
    (D + n) * (17 * D - 15 * n) - 16 * D * (D - n) = D * D + 18 * D * n - 15 * n * n ∧
    0 < D * D + 18 * D * n - 15 * n * n := by
  constructor
  · have h1 : (D + n) * (17 * D - 15 * n) = 17 * (D * D) + 2 * (D * n) - 15 * (n * n) := by
      rw [Int.add_mul, Int.mul_sub, Int.mul_sub]
      have p1 : D * (17 * D) = 17 * (D * D) := by rw [← Int.mul_assoc, Int.mul_comm D 17, Int.mul_assoc]
      have p2 : D * (15 * n) = 15 * (D * n) := by rw [← Int.mul_assoc, Int.mul_comm D 15, Int.mul_assoc]
      have p3 : n * (17 * D) = 17 * (D * n) := by rw [← Int.mul_assoc, Int.mul_comm n 17, Int.mul_assoc, Int.mul_comm n D]
      have p4 : n * (15 * n) = 15 * (n * n) := by rw [← Int.mul_assoc, Int.mul_comm n 15, Int.mul_assoc]
      rw [p1, p2, p3, p4]; omega
    have h2 : 16 * D * (D - n) = 16 * (D * D) - 16 * (D * n) := by
      rw [Int.mul_sub]
      have q1 : 16 * D * D = 16 * (D * D) := Int.mul_assoc 16 D D
      have q2 : 16 * D * n = 16 * (D * n) := Int.mul_assoc 16 D n
      rw [q1, q2]
    have h3 : 18 * D * n = 18 * (D * n) := Int.mul_assoc 18 D n
    have h4 : 15 * n * n = 15 * (n * n) := Int.mul_assoc 15 n n
    rw [h1, h2, h3, h4]; omega
  · have hDD : 0 < D * D := Int.mul_pos hD hD
    have hgap : 0 ≤ (6 * D - 5 * n) * n := Int.mul_nonneg (by omega) hn0
    have hexp : (6 * D - 5 * n) * n = 6 * (D * n) - 5 * (n * n) := by
      rw [Int.sub_mul, Int.mul_assoc, Int.mul_assoc]
    have h3 : 18 * D * n = 18 * (D * n) := Int.mul_assoc 18 D n
    have h4 : 15 * n * n = 15 * (n * n) := Int.mul_assoc 15 n n
    rw [h3, h4]; omega
