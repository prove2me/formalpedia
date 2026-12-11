-- Prove2me | solution 1 for QuantumMorphogenesis.T13_equal_decay_completing_square
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:20:51.121397+00:00
-- url     : https://prove2.me/submissions/438b3d3f-57dd-4d2e-97ad-584af456139a

theorem solution (a b u : Int) :
    4 * ((a + u) * (b - u)) = (a + b) * (a + b) - (2 * u - (b - a)) * (2 * u - (b - a)) := by
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  have h1 : b * a = a * b := by ac_rfl
  have h2 : u * b = b * u := by ac_rfl
  have h3 : 2 * u * b = 2 * (b * u) := by ac_rfl
  have h4 : 2 * u * a = 2 * (a * u) := by ac_rfl
  have h5 : b * (2 * u) = 2 * (b * u) := by ac_rfl
  have h6 : a * (2 * u) = 2 * (a * u) := by ac_rfl
  have h7 : 2 * u * (2 * u) = 4 * (u * u) := by ac_rfl
  rw [h1, h2, h3, h4, h5, h6, h7]
  omega
