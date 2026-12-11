-- Prove2me | solution 1 for QuantumCRNT.T10_clock_zeno_peak_cubic_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:36:20.153872+00:00
-- url     : https://prove2.me/submissions/c455be97-6c32-4b05-a66f-1261826bbc48

theorem solution (v : Int) :
    (v + 1) * (v + 1) * (v * v + 10 * v + 9) - (v * v + 2 * v + 9) * (v * v + 2 * v + 9) =
    8 * (v * v * v + v * v - v - 9) := by
  simp only [Int.add_mul, Int.mul_add, Int.mul_sub, Int.one_mul, Int.mul_one]
  have h3a : v * (v * v) = v * v * v := by ac_rfl
  have h3b : v * (10 * v) = 10 * (v * v) := by ac_rfl
  have h3c : v * v * (10 * v) = 10 * (v * v * v) := by ac_rfl
  have h3d : v * v * (2 * v) = 2 * (v * v * v) := by ac_rfl
  have h3e : 2 * v * (v * v) = 2 * (v * v * v) := by ac_rfl
  have h2a : 2 * v * (2 * v) = 4 * (v * v) := by ac_rfl
  have h2b : v * v * 9 = 9 * (v * v) := by ac_rfl
  have h2d : v * 9 = 9 * v := by ac_rfl
  have h2i : 2 * v * 9 = 18 * v := by ac_rfl
  have h2j : 9 * (2 * v) = 18 * v := by ac_rfl
  rw [h3c, h3d, h3e, h2a, h2b, h2i, h2j, h3b, h3a, h2d]
  omega
