-- Prove2me | solution 2 for NDLEnergy.kantorovich_dirichlet_pairwise_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:03:16.11485+00:00
-- url     : https://prove2.me/submissions/cb0d2523-ad79-4605-b9bc-733c21bed956

import Definitions.hex_b3.hex_57.Def_NormalizedDistanceLaplacianEnergyCore_9N4TBM
import Theorems.hex_8a.hex_44.Thm_NDLEnergy_sq_nonneg_int

open NDLEnergy

theorem solution (d xu xv : Int) :
    d * ((xu - xv) * (xu - xv)) = d * (xu * xu) + d * (xv * xv) - 2 * d * (xu * xv) ∧
      (0 ≤ d → 0 ≤ d * ((xu - xv) * (xu - xv))) := by
  have hsq : (xu - xv) * (xu - xv) = xu * xu + xv * xv - 2 * (xu * xv) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm xv xu]
    omega
  constructor
  · rw [hsq, Int.mul_sub, Int.mul_add]
    have e1 : d * (2 * (xu * xv)) = 2 * d * (xu * xv) := by
      rw [← Int.mul_assoc d 2 (xu * xv), Int.mul_comm d 2]
    rw [e1]
  · intro hd
    exact Int.mul_nonneg hd (sq_nonneg_int (xu - xv))
