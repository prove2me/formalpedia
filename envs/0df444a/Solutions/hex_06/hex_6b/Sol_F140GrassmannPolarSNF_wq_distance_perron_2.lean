-- Prove2me | solution 2 for F140GrassmannPolarSNF.wq_distance_perron
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T22:49:17.895372+00:00
-- url     : https://prove2.me/submissions/8245e38a-eb82-4cff-8337-d2e9697f8e62

theorem solution (q : Int) :
    2 * ((q + 1) * (q * q + 1)) - 2 - q * (q + 1) = 2 * (q * (q * q)) + q * q + q := by
  have h1 : (q + 1) * (q * q + 1) = q * (q * q) + q * q + q + 1 := by
    rw [Int.add_mul, Int.one_mul, Int.mul_add, Int.mul_one]
    omega
  have h2 : q * (q + 1) = q * q + q := by rw [Int.mul_add, Int.mul_one]
  omega
