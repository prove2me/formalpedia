-- Prove2me | solution 1 for QuantumCRNT.T18_L3_A1_discriminant
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:38:18.889969+00:00
-- url     : https://prove2.me/submissions/2ba04bb5-ee88-43d0-bfc3-8976c43647d4

theorem solution (k Om g : Int) :
    (2 * g + 5 * k) * (2 * g + 5 * k) - 8 * (4 * (Om * Om) + 2 * (g * k) + 3 * (k * k)) =
    (2 * g + k) * (2 * g + k) - 32 * (Om * Om) := by
  simp only [Int.add_mul, Int.mul_add]
  have h1 : 2 * g * (2 * g) = 4 * (g * g) := by ac_rfl
  have h2 : 2 * g * (5 * k) = 10 * (g * k) := by ac_rfl
  have h3 : 5 * k * (2 * g) = 10 * (g * k) := by ac_rfl
  have h4 : 5 * k * (5 * k) = 25 * (k * k) := by ac_rfl
  have h5 : 2 * g * k = 2 * (g * k) := by ac_rfl
  have h6 : k * (2 * g) = 2 * (g * k) := by ac_rfl
  rw [h1, h2, h3, h4, h5, h6]
  omega
