-- Prove2me | solution 2 for NDLEnergy.symplectic_energy_numerator_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:04:46.539837+00:00
-- url     : https://prove2.me/submissions/b330bd7f-d48f-4f60-8a09-6234f5af3c46

import Definitions.hex_b3.hex_57.Def_NormalizedDistanceLaplacianEnergyCore_9N4TBM

open NDLEnergy

theorem solution (q Q mpos mneg : Int) :
    mpos * ((q - 2) * Q + (q - 1)) + mneg * ((q - 2) * Q - (q - 1)) =
      (mpos + mneg) * ((q - 2) * Q) - (mneg - mpos) * (q - 1) ∧
      (3 ≤ q → q ≤ Q → q - 1 ≤ (q - 2) * Q) := by
  constructor
  · have e1 : mpos * ((q - 2) * Q + (q - 1)) = mpos * ((q - 2) * Q) + mpos * (q - 1) := Int.mul_add _ _ _
    have e2 : mneg * ((q - 2) * Q - (q - 1)) = mneg * ((q - 2) * Q) - mneg * (q - 1) := Int.mul_sub _ _ _
    have e3 : (mpos + mneg) * ((q - 2) * Q) = mpos * ((q - 2) * Q) + mneg * ((q - 2) * Q) := Int.add_mul _ _ _
    have e4 : (mneg - mpos) * (q - 1) = mneg * (q - 1) - mpos * (q - 1) := Int.sub_mul _ _ _
    rw [e1, e2, e3, e4]
    omega
  · intro hq hQ
    have hq2 : 1 ≤ q - 2 := by omega
    have h1 : (q - 2) * q ≤ (q - 2) * Q := Int.mul_le_mul_of_nonneg_left hQ (by omega)
    have h2 : (q - 2) * q - (q - 1) = (q - 3) * q + 1 := by
      rw [Int.sub_mul, Int.sub_mul]; omega
    have h3 : 0 ≤ (q - 3) * q := Int.mul_nonneg (by omega) (by omega)
    omega
