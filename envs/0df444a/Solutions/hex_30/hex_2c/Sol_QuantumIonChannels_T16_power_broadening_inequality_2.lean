-- Prove2me | solution 2 for QuantumIonChannels.T16_power_broadening_inequality
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:18:25.248628+00:00
-- url     : https://prove2.me/submissions/34d951ce-ba52-4c6c-9e07-25e2a0d98f33

import Theorems.hex_46.hex_5a.Thm_QuantumIonChannels_T15_power_broadening_sos_identity
import Theorems.hex_5a.hex_be.Thm_QuantumIonChannels_sq_nonneg

open QuantumIonChannels

theorem solution (A y : Int) (hA : A ≥ 0) (hy : y ≥ 0) :
    27 * A * (y * y) ≤ 4 * ((A + y) * (A + y) * (A + y)) := by
  have hid := T15_power_broadening_sos_identity A y
  have hsq : (y - 2 * A) * (y - 2 * A) ≥ 0 := sq_nonneg (y - 2 * A)
  have hpos : 4 * y + A ≥ 0 := by omega
  have hprod : (y - 2 * A) * (y - 2 * A) * (4 * y + A) ≥ 0 := Int.mul_nonneg hsq hpos
  omega
