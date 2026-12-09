-- Prove2me | solution 1 for RH1E6S01.part_010_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-19T23:44:20.023198+00:00
-- url     : https://prove2.me/submissions/3e15a8e5-0202-4adb-8d8b-172e499600fc

import Definitions.hex_0f.hex_ff.Def_RH1E6S01_D010_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S01

theorem band_0086 : RS5.BandZeros ((10275556466 : ℝ) / 65536) ((10280711250 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S01_0086.s0 RH1E6S01_0086.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S01_0086.s0 RH1E6S01_0086.rest = RH1E6S01_0086.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S01_0086.s0 :: RH1E6S01_0086.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S01_0086.s0.t = ((10275556466 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0086.s0]
  have e1 : RH1E6S01_0086.sL.t = ((10280711250 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0086.sL]
  rw [e0, e1] at h
  exact h

theorem band_0087 : RS5.BandZeros ((10280711250 : ℝ) / 65536) ((10285875945 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S01_0087.s0 RH1E6S01_0087.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S01_0087.s0 RH1E6S01_0087.rest = RH1E6S01_0087.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S01_0087.s0 :: RH1E6S01_0087.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S01_0087.s0.t = ((10280711250 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0087.s0]
  have e1 : RH1E6S01_0087.sL.t = ((10285875945 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0087.sL]
  rw [e0, e1] at h
  exact h

theorem part_010_3 : RS5.BandZeros ((10275556466 : ℝ) / 65536) ((10285875945 : ℝ) / 65536) 254 := by
  have g0 := band_0086
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0087
  exact g1

end RH1E6S01
open RH1E6S01 in
theorem solution : RS5.BandZeros ((10275556466 : ℝ) / 65536) ((10285875945 : ℝ) / 65536) 254 := by
  apply RH1E6S01.part_010_3 <;> assumption
