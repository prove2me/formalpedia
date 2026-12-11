-- Prove2me | solution 1 for LogConcaveBarriers.kappa_half_value_and_positivity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:40:51.832031+00:00
-- url     : https://prove2.me/submissions/2fc43b78-f918-4268-9ba9-ca72849d5bef

theorem solution (s : Int) :
    let t := s - 1
    (6 * (t * t) + (15 - 8 * s) - (12 * (t * t) - 8 * s * (t * t * t) + 3 * (t * t * t * t)) -
      (26 - 16 * s) = (s * s - 2) * (5 * s * s - 12 * s + 10)) ∧
    (8 * 8 * 2 > 11 * 11) := by
  dsimp only
  constructor
  · simp only [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.one_mul, Int.mul_one]
    have h1 : 8 * s * (s * s * s) = 8 * (s * s * s * s) := by ac_rfl
    have h2 : 8 * s * (s * s) = 8 * (s * s * s) := by ac_rfl
    have h3 : 8 * s * s = 8 * (s * s) := by ac_rfl
    have h4 : s * s * (5 * s * s) = 5 * (s * s * s * s) := by ac_rfl
    have h5 : s * s * (12 * s) = 12 * (s * s * s) := by ac_rfl
    have h6 : s * s * 10 = 10 * (s * s) := by ac_rfl
    have h7 : 2 * (5 * s * s) = 10 * (s * s) := by ac_rfl
    have h8 : 2 * (12 * s) = 24 * s := by ac_rfl
    rw [h1, h2, h3, h4, h5, h6, h7, h8]
    omega
  · decide
