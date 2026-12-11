-- Prove2me | solution 2 for QuantumMorphogenesis.T04_bloch_sphere_inward_drift_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:18:32.117948+00:00
-- url     : https://prove2.me/submissions/3b737be1-393f-4947-ac96-45b67055be94

theorem solution (z z0 gp gz : Int) :
    -(gz + 2 * gp) * (1 - z * z) - 2 * gz * z * (z - z0) =
    -(2 * gp * (1 - z * z)) - gz * ((z - z0) * (z - z0) + (1 - z0 * z0)) := by
  simp only [Int.neg_mul, Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_one]
  have h1 : 2 * gz * z * z = 2 * (gz * (z * z)) := by ac_rfl
  have h2 : 2 * gz * z * z0 = 2 * (gz * (z * z0)) := by ac_rfl
  have h3 : gz * (z0 * z) = gz * (z * z0) := by ac_rfl
  rw [h1, h2, h3]
  omega
