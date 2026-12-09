-- Prove2me | solution 1 for RH1E6S15.part_018_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T08:57:40.409389+00:00
-- url     : https://prove2.me/submissions/b7552f66-288e-45a6-9980-4e12db991bef

import Definitions.hex_79.hex_d6.Def_RH1E6S15_D018_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S15

theorem band_0150 : RS5.BandZeros ((56369156107 : ℝ) / 65536) ((56373579278 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S15_0150.s0 RH1E6S15_0150.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S15_0150.s0 RH1E6S15_0150.rest = RH1E6S15_0150.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S15_0150.s0 :: RH1E6S15_0150.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S15_0150.s0.t = ((56369156107 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S15_0150.s0]
  have e1 : RH1E6S15_0150.sL.t = ((56373579278 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S15_0150.sL]
  rw [e0, e1] at h
  exact h

theorem band_0151 : RS5.BandZeros ((56373579278 : ℝ) / 65536) ((56377997838 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S15_0151.s0 RH1E6S15_0151.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S15_0151.s0 RH1E6S15_0151.rest = RH1E6S15_0151.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S15_0151.s0 :: RH1E6S15_0151.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S15_0151.s0.t = ((56373579278 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S15_0151.s0]
  have e1 : RH1E6S15_0151.sL.t = ((56377997838 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S15_0151.sL]
  rw [e0, e1] at h
  exact h

theorem part_018_3 : RS5.BandZeros ((56369156107 : ℝ) / 65536) ((56377997838 : ℝ) / 65536) 254 := by
  have g0 := band_0150
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0151
  exact g1

end RH1E6S15
open RH1E6S15 in
theorem solution : RS5.BandZeros ((56369156107 : ℝ) / 65536) ((56377997838 : ℝ) / 65536) 254 := by
  apply RH1E6S15.part_018_3 <;> assumption
