-- Prove2me | solution 1 for BookProof.ChapterThermalTemperatureCore.thermal_temperature_eq_energy_expectation_coth
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-10T16:33:58.35552+00:00
-- url     : https://prove2.me/submissions/714fa813-22c2-401d-af42-33a192d0c4e5

-- Generated from ChapterThermalTemperatureCore.lean — solution of BookProof.ChapterThermalTemperatureCore.thermal_temperature_eq_energy_expectation_coth
import Mathlib
import Definitions.hex_80.hex_2c.Def_ChapterThermalTemperatureCore
import Theorems.hex_41.hex_2a.Thm_BookProof_ChapterBoseEinstein_boseEinstein_pos
import Theorems.hex_a0.hex_5f.Thm_BookProof_ChapterBoseEinstein_thermalTemperature_boseEinstein_eq_coth
import Theorems.hex_4f.hex_27.Thm_BookProof_ChapterCoherentOccupation_thermalOccupation_energy
import Definitions.hex_22.hex_36.Def_ChapterCoherentOccupation
import Definitions.hex_ce.hex_d4.Def_ChapterBoseEinstein
import Definitions.hex_4a.hex_08.Def_ChapterCoherentTemperature
open BookProof.ChapterThermalTemperatureCore



noncomputable section


open BookProof.ChapterCoherentTemperature BookProof.ChapterCoherentOccupation
open BookProof.ChapterBoseEinstein

variable {r : ℝ}

set_option maxHeartbeats 1000000 in
theorem solution {x : ℝ} (hx : 0 < x) :
    Real.cosh (x / 2) / (2 * Real.sinh (x / 2))
      = ∑' n : ℕ, ((n : ℝ) + 1 / 2) * thermalProb (boseEinstein x) n := by

  rw [thermalOccupation_energy (le_of_lt (boseEinstein_pos hx)),
    ← thermalTemperature_boseEinstein_eq_coth hx, thermalTemperature]
