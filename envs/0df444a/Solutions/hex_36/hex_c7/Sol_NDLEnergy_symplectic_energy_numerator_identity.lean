-- Prove2me | solution 1 for NDLEnergy.symplectic_energy_numerator_identity
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T15:00:53.937962+00:00
-- url     : https://prove2.me/submissions/9ada080d-7965-4902-90f3-71b90a0d928f

import Definitions.hex_b3.hex_57.Def_NormalizedDistanceLaplacianEnergyCore_9N4TBM

open NDLEnergy
theorem solution (q Q mpos mneg : Int) :
    mpos * ((q - 2) * Q + (q - 1)) + mneg * ((q - 2) * Q - (q - 1)) =
      (mpos + mneg) * ((q - 2) * Q) - (mneg - mpos) * (q - 1) ∧
      (3 ≤ q → q ≤ Q → q - 1 ≤ (q - 2) * Q) := by
  refine ⟨by grind, fun h3 hQ => ?_⟩
  have h : (q - 2) * q ≤ (q - 2) * Q := Int.mul_le_mul_of_nonneg_left hQ (by omega)
  have h2 : (q - 2) * q = (q - 2) * (q - 3) + 3 * q - 6 := by grind
  have h4 : 0 ≤ (q - 2) * (q - 3) := Int.mul_nonneg (by omega) (by omega)
  omega
