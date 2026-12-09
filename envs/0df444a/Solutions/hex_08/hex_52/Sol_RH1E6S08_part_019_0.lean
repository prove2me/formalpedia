-- Prove2me | solution 1 for RH1E6S08.part_019_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T04:48:55.531955+00:00
-- url     : https://prove2.me/submissions/095c1392-96bb-4d5f-b4eb-b27aa6b3a7a7

import Definitions.hex_d1.hex_03.Def_RH1E6S08_D019_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S08

theorem band_0152 : RS5.BandZeros ((33471770030 : ℝ) / 65536) ((33476387288 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0152.s0 RH1E6S08_0152.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0152.s0 RH1E6S08_0152.rest = RH1E6S08_0152.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0152.s0 :: RH1E6S08_0152.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0152.s0.t = ((33471770030 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0152.s0]
  have e1 : RH1E6S08_0152.sL.t = ((33476387288 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0152.sL]
  rw [e0, e1] at h
  exact h

theorem band_0153 : RS5.BandZeros ((33476387288 : ℝ) / 65536) ((33481031984 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0153.s0 RH1E6S08_0153.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0153.s0 RH1E6S08_0153.rest = RH1E6S08_0153.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0153.s0 :: RH1E6S08_0153.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0153.s0.t = ((33476387288 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0153.s0]
  have e1 : RH1E6S08_0153.sL.t = ((33481031984 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0153.sL]
  rw [e0, e1] at h
  exact h

theorem part_019_0 : RS5.BandZeros ((33471770030 : ℝ) / 65536) ((33481031984 : ℝ) / 65536) 254 := by
  have g0 := band_0152
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0153
  exact g1

end RH1E6S08
open RH1E6S08 in
theorem solution : RS5.BandZeros ((33471770030 : ℝ) / 65536) ((33481031984 : ℝ) / 65536) 254 := by
  apply RH1E6S08.part_019_0 <;> assumption
