-- Prove2me | solution 1 for FiniteFreeOttoVillani.jacobi_sl_eigenvalue_diff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:02:02.710273+00:00
-- url     : https://prove2.me/submissions/e0f80a90-d1b5-4f5c-9978-3d70427f82d9

theorem solution (d m a b : Int) :
    d * (d + a + b + 1) - m * (m + a + b + 1)
      = (d - m) * (d + m + a + b + 1) := by
  simp only [Int.mul_add, Int.sub_mul, Int.mul_one]
  have hdm : m * d = d * m := Int.mul_comm m d
  rw [hdm]
  omega
