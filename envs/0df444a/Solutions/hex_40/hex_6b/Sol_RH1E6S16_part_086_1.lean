-- Prove2me | solution 1 for RH1E6S16.part_086_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T19:12:28.092831+00:00
-- url     : https://prove2.me/submissions/0801831d-ce90-4977-9937-644d194a822e

import Definitions.hex_b2.hex_43.Def_RH1E6S16_D086_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem band_0690 : RS5.BandZeros ((62015272747 : ℝ) / 65536) ((62019655280 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0690.s0 RH1E6S16_0690.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0690.s0 RH1E6S16_0690.rest = RH1E6S16_0690.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0690.s0 :: RH1E6S16_0690.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0690.s0.t = ((62015272747 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0690.s0]
  have e1 : RH1E6S16_0690.sL.t = ((62019655280 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0690.sL]
  rw [e0, e1] at h
  exact h

theorem band_0691 : RS5.BandZeros ((62019655280 : ℝ) / 65536) ((62024040494 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0691.s0 RH1E6S16_0691.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0691.s0 RH1E6S16_0691.rest = RH1E6S16_0691.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0691.s0 :: RH1E6S16_0691.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0691.s0.t = ((62019655280 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0691.s0]
  have e1 : RH1E6S16_0691.sL.t = ((62024040494 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0691.sL]
  rw [e0, e1] at h
  exact h

theorem part_086_1 : RS5.BandZeros ((62015272747 : ℝ) / 65536) ((62024040494 : ℝ) / 65536) 254 := by
  have g0 := band_0690
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0691
  exact g1

end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((62015272747 : ℝ) / 65536) ((62024040494 : ℝ) / 65536) 254 := by
  apply RH1E6S16.part_086_1 <;> assumption
