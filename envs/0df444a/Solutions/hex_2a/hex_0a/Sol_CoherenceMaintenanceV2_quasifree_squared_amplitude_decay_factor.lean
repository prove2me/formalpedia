-- Prove2me | solution 1 for CoherenceMaintenanceV2.quasifree_squared_amplitude_decay_factor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T00:51:26.231981+00:00
-- url     : https://prove2.me/submissions/101ceb90-4b8d-4cb4-ac61-27dd91c39df0

import Definitions.hex_9e.hex_ac.Def_CoherenceMaintenanceV2_8RZAPN

open CoherenceMaintenanceV2

theorem solution (K L : Nat) (hL : L + 2 ≤ K) :
    4 * (2 ^ (K - (L + 2))) ^ 2 = (2 ^ (K - (L + 1))) ^ 2 := by
  have h1 : K - (L + 1) = (K - (L + 2)) + 1 := by omega
  rw [h1]
  have h2 : 2 ^ (K - (L + 2) + 1) = 2 ^ (K - (L + 2)) * 2 := Nat.pow_succ _ _
  rw [h2, Nat.mul_pow, Nat.mul_comm]
