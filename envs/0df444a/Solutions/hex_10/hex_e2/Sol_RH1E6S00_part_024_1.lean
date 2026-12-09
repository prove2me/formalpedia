-- Prove2me | solution 1 for RH1E6S00.part_024_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-19T21:35:33.554418+00:00
-- url     : https://prove2.me/submissions/30656b01-656d-47cb-9d66-5750b8e22c7f

import Definitions.hex_04.hex_6d.Def_RH1E6S00_D024_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S00

theorem band_0194 : RS5.BandZeros ((7594116349 : ℝ) / 65536) ((7599440251 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S00_0194.s0 RH1E6S00_0194.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S00_0194.s0 RH1E6S00_0194.rest = RH1E6S00_0194.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S00_0194.s0 :: RH1E6S00_0194.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S00_0194.s0.t = ((7594116349 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S00_0194.s0]
  have e1 : RH1E6S00_0194.sL.t = ((7599440251 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S00_0194.sL]
  rw [e0, e1] at h
  exact h

theorem band_0195 : RS5.BandZeros ((7599440251 : ℝ) / 65536) ((7604763773 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S00_0195.s0 RH1E6S00_0195.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S00_0195.s0 RH1E6S00_0195.rest = RH1E6S00_0195.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S00_0195.s0 :: RH1E6S00_0195.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S00_0195.s0.t = ((7599440251 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S00_0195.s0]
  have e1 : RH1E6S00_0195.sL.t = ((7604763773 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S00_0195.sL]
  rw [e0, e1] at h
  exact h

theorem part_024_1 : RS5.BandZeros ((7594116349 : ℝ) / 65536) ((7604763773 : ℝ) / 65536) 254 := by
  have g0 := band_0194
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0195
  exact g1

end RH1E6S00
open RH1E6S00 in
theorem solution : RS5.BandZeros ((7594116349 : ℝ) / 65536) ((7604763773 : ℝ) / 65536) 254 := by
  apply RH1E6S00.part_024_1 <;> assumption
