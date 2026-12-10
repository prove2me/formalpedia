-- Prove2me | solution 1 for FiniteFreeOttoVillani.jacobi_bc_parallelogram_4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:00:26.782297+00:00
-- url     : https://prove2.me/submissions/1e70ec3d-2bba-49c6-9efd-132346a8a419

theorem solution (v1 v2 v3 v4 : Int) :
    ((v2 - v1) * (v2 - v1) + (v2 + v1) * (v2 + v1))
      + ((v3 - v1) * (v3 - v1) + (v3 + v1) * (v3 + v1))
      + ((v4 - v1) * (v4 - v1) + (v4 + v1) * (v4 + v1))
      + ((v3 - v2) * (v3 - v2) + (v3 + v2) * (v3 + v2))
      + ((v4 - v2) * (v4 - v2) + (v4 + v2) * (v4 + v2))
      + ((v4 - v3) * (v4 - v3) + (v4 + v3) * (v4 + v3))
      = 6 * (v1 * v1 + v2 * v2 + v3 * v3 + v4 * v4) := by
  simp only [Int.mul_add, Int.add_mul, Int.sub_mul, Int.mul_sub]
  have h12 : v1 * v2 = v2 * v1 := Int.mul_comm v1 v2
  have h13 : v1 * v3 = v3 * v1 := Int.mul_comm v1 v3
  have h14 : v1 * v4 = v4 * v1 := Int.mul_comm v1 v4
  have h23 : v2 * v3 = v3 * v2 := Int.mul_comm v2 v3
  have h24 : v2 * v4 = v4 * v2 := Int.mul_comm v2 v4
  have h34 : v3 * v4 = v4 * v3 := Int.mul_comm v3 v4
  rw [h12, h13, h14, h23, h24, h34]
  omega
