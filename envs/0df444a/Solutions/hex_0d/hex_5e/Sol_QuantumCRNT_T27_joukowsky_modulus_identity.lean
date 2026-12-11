-- Prove2me | solution 1 for QuantumCRNT.T27_joukowsky_modulus_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:40:23.375093+00:00
-- url     : https://prove2.me/submissions/1c512394-9ff3-4ab3-934f-34818fad9cb3

theorem solution (x y a : Int) :
    (x * x - y * y + a * a) * (x * x - y * y + a * a) + (2 * x * y) * (2 * x * y) =
    (x * x + y * y - a * a) * (x * x + y * y - a * a) + 4 * (a * a) * (x * x) := by
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  have h1 : x * x * (y * y) = y * y * (x * x) := by ac_rfl
  have h2 : x * x * (a * a) = a * a * (x * x) := by ac_rfl
  have h3 : y * y * (a * a) = a * a * (y * y) := by ac_rfl
  have h4 : 2 * x * y * (2 * x * y) = 4 * (y * y * (x * x)) := by ac_rfl
  have h5 : 4 * (a * a) * (x * x) = 4 * (a * a * (x * x)) := by ac_rfl
  rw [h1, h2, h3, h4, h5]
  omega
