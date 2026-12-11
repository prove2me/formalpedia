-- Prove2me | solution 2 for UnitaryMultFiniteFree.thm11_calogero_moser_shift_combinatorial
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:16:21.137042+00:00
-- url     : https://prove2.me/submissions/4d14fad5-aa15-482d-b7de-088a0e5f6629

theorem solution (n : Int) :
    3 * (n * (n - 1)) + n * (n - 1) * (n - 2) = n * (n * n - 1) := by
  have h1 : n * (n - 1) = n * n - n := by rw [Int.mul_sub, Int.mul_one]
  have h2 : n * (n - 1) * (n - 2) = n * n * n - 3 * (n * n) + 2 * n := by
    rw [h1, Int.mul_sub, Int.sub_mul, Int.sub_mul]
    have p1 : n * n * 2 = 2 * (n * n) := Int.mul_comm (n * n) 2
    have p2 : n * 2 = 2 * n := Int.mul_comm n 2
    rw [p1, p2]
    omega
  have h3 : n * (n * n - 1) = n * n * n - n := by
    rw [Int.mul_sub, Int.mul_one, Int.mul_assoc]
  rw [h2, h1, h3]
  omega
