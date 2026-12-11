-- Prove2me | solution 1 for SphericalTomaszewskiAll24.thm1_fourth_moment_universal_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:50:00.27597+00:00
-- url     : https://prove2.me/submissions/5d262408-c7b9-4616-a308-08462ec297d2

import Definitions.hex_cc.hex_d6.Def_SphericalTomaszewskiAll24_8BN9RJ

open SphericalTomaszewskiAll24

theorem solution (d mu2 e2 e4 s22 : Int)
    (hd : 0 < d) (he2 : 0 ≤ e2) (hs22 : 0 ≤ s22)
    (h2 : 2 * e2 ≤ mu2) (h4 : 12 * e4 ≤ mu2 * e2) :
    48 * d * (d + 2) * (e2 * e2) + 1152 * (d + 2) * e4 - 96 * d * s22 ≤
    4 * (6 * d + 24) * (d + 2) * (mu2 * e2) := by
  have hA : 2 * (e2 * e2) ≤ mu2 * e2 := by
    have := Int.mul_le_mul_of_nonneg_right h2 he2
    simpa [Int.mul_assoc] using this
  have h1 : 24 * d * (d + 2) * (2 * (e2 * e2)) ≤ 24 * d * (d + 2) * (mu2 * e2) := by
    apply Int.mul_le_mul_of_nonneg_left hA
    exact Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
  have h2' : 96 * (d + 2) * (12 * e4) ≤ 96 * (d + 2) * (mu2 * e2) := by
    apply Int.mul_le_mul_of_nonneg_left h4
    exact Int.mul_nonneg (by omega) (by omega)
  have h3 : 0 ≤ 96 * d * s22 := Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) hs22
  have eq1 : 48 * d * (d + 2) * (e2 * e2) = 24 * d * (d + 2) * (2 * (e2 * e2)) := by
    have c1 : (48 : Int) = 24 * 2 := rfl
    rw [c1]
    simp only [Int.mul_assoc]
    rw [Int.mul_left_comm 2 d, Int.mul_left_comm 2 (d + 2)]
  have eq2 : 1152 * (d + 2) * e4 = 96 * (d + 2) * (12 * e4) := by
    have c2 : (1152 : Int) = 96 * 12 := rfl
    rw [c2]
    simp only [Int.mul_assoc]
    rw [Int.mul_left_comm 12 (d + 2)]
  have eqR : 4 * (6 * d + 24) * (d + 2) * (mu2 * e2) =
      24 * d * (d + 2) * (mu2 * e2) + 96 * (d + 2) * (mu2 * e2) := by
    have hcoef : 4 * (6 * d + 24) = 24 * d + 96 := by omega
    rw [hcoef, Int.add_mul, Int.add_mul]
  rw [eq1, eq2, eqR]
  omega
