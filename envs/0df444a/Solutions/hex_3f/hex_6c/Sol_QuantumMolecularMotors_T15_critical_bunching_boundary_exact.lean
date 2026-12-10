-- Prove2me | solution 1 for QuantumMolecularMotors.T15_critical_bunching_boundary_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:16:20.273247+00:00
-- url     : https://prove2.me/submissions/ae0eacb5-2c1c-42c0-97ab-692f3c215974

theorem solution (A : Int) :
    (2 - A) * ((A * A) * (A + 2)) + (A - 2) * ((A * A) * (A + 2)) = 0 := by
  rw [← Int.add_mul]
  have h : (2 - A) + (A - 2) = 0 := by omega
  rw [h, Int.zero_mul]
