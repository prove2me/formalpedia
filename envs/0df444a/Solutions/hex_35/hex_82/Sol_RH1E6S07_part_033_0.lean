-- Prove2me | solution 1 for RH1E6S07.part_033_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T00:27:16.135309+00:00
-- url     : https://prove2.me/submissions/fe6fed02-42f3-4b60-8218-1e538bcc01d6

import Definitions.hex_fc.hex_d5.Def_RH1E6S07_D033_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S07

theorem band_0264 : RS5.BandZeros ((30723910944 : ℝ) / 65536) ((30728547865 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S07_0264.s0 RH1E6S07_0264.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S07_0264.s0 RH1E6S07_0264.rest = RH1E6S07_0264.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S07_0264.s0 :: RH1E6S07_0264.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S07_0264.s0.t = ((30723910944 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0264.s0]
  have e1 : RH1E6S07_0264.sL.t = ((30728547865 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0264.sL]
  rw [e0, e1] at h
  exact h

theorem band_0265 : RS5.BandZeros ((30728547865 : ℝ) / 65536) ((30733218208 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S07_0265.s0 RH1E6S07_0265.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S07_0265.s0 RH1E6S07_0265.rest = RH1E6S07_0265.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S07_0265.s0 :: RH1E6S07_0265.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S07_0265.s0.t = ((30728547865 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0265.s0]
  have e1 : RH1E6S07_0265.sL.t = ((30733218208 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0265.sL]
  rw [e0, e1] at h
  exact h

theorem part_033_0 : RS5.BandZeros ((30723910944 : ℝ) / 65536) ((30733218208 : ℝ) / 65536) 254 := by
  have g0 := band_0264
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0265
  exact g1

end RH1E6S07
open RH1E6S07 in
theorem solution : RS5.BandZeros ((30723910944 : ℝ) / 65536) ((30733218208 : ℝ) / 65536) 254 := by
  apply RH1E6S07.part_033_0 <;> assumption
