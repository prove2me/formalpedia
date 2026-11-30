-- Prove2me | solution 1 for BookProof.ChapterThermalTemperatureCore.geometricOccupancy_tsum_one
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-10T16:33:50.035747+00:00
-- url     : https://prove2.me/submissions/2ae817bf-86c1-4719-8a51-1752afd9b711

-- Generated from ChapterThermalTemperatureCore.lean — solution of BookProof.ChapterThermalTemperatureCore.geometricOccupancy_tsum_one
import Mathlib
import Definitions.hex_80.hex_2c.Def_ChapterThermalTemperatureCore
import Theorems.hex_b5.hex_bf.Thm_BookProof_ChapterThermalTemperatureCore_geometricMean_nonneg
import Theorems.hex_9b.hex_36.Thm_BookProof_ChapterThermalTemperatureCore_geometricOccupancy_eq_thermalProb
import Theorems.hex_50.hex_2c.Thm_BookProof_ChapterCoherentTemperature_thermalProb_tsum_one
import Definitions.hex_22.hex_36.Def_ChapterCoherentOccupation
import Definitions.hex_ce.hex_d4.Def_ChapterBoseEinstein
import Definitions.hex_4a.hex_08.Def_ChapterCoherentTemperature
open BookProof.ChapterThermalTemperatureCore



noncomputable section


open BookProof.ChapterCoherentTemperature BookProof.ChapterCoherentOccupation
open BookProof.ChapterBoseEinstein

variable {r : ℝ}

set_option maxHeartbeats 1000000 in
theorem solution (h0 : 0 ≤ r) (h1 : r < 1) :
    ∑' n : ℕ, geometricOccupancy r n = 1 := by

  rw [tsum_congr (geometricOccupancy_eq_thermalProb h0 h1)]
  exact thermalProb_tsum_one (geometricMean_nonneg h0 h1)
