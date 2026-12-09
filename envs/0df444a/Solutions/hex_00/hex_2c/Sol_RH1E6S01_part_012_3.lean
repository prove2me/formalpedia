-- Prove2me | solution 1 for RH1E6S01.part_012_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-19T23:49:05.293185+00:00
-- url     : https://prove2.me/submissions/770c4583-d584-4454-8d50-2cd53c9bb716

import Definitions.hex_eb.hex_0a.Def_RH1E6S01_D012_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S01

theorem band_0102 : RS5.BandZeros ((10358185343 : ℝ) / 65536) ((10363325895 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S01_0102.s0 RH1E6S01_0102.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S01_0102.s0 RH1E6S01_0102.rest = RH1E6S01_0102.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S01_0102.s0 :: RH1E6S01_0102.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S01_0102.s0.t = ((10358185343 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0102.s0]
  have e1 : RH1E6S01_0102.sL.t = ((10363325895 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0102.sL]
  rw [e0, e1] at h
  exact h

theorem band_0103 : RS5.BandZeros ((10363325895 : ℝ) / 65536) ((10368486513 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S01_0103.s0 RH1E6S01_0103.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S01_0103.s0 RH1E6S01_0103.rest = RH1E6S01_0103.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S01_0103.s0 :: RH1E6S01_0103.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S01_0103.s0.t = ((10363325895 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0103.s0]
  have e1 : RH1E6S01_0103.sL.t = ((10368486513 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0103.sL]
  rw [e0, e1] at h
  exact h

theorem part_012_3 : RS5.BandZeros ((10358185343 : ℝ) / 65536) ((10368486513 : ℝ) / 65536) 254 := by
  have g0 := band_0102
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0103
  exact g1

end RH1E6S01
open RH1E6S01 in
theorem solution : RS5.BandZeros ((10358185343 : ℝ) / 65536) ((10368486513 : ℝ) / 65536) 254 := by
  apply RH1E6S01.part_012_3 <;> assumption
