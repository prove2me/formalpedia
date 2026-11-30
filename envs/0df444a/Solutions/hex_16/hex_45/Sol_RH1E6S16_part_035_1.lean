-- Prove2me | solution 1 for RH1E6S16.part_035_1
-- status  : ACCEPTED   (prove)
-- author  : @alon yuval
-- created : 2026-11-23T16:05:00.839637+00:00
-- url     : https://prove2.me/submissions/0819006f-aea3-4c29-b901-388bd6211d2a

import Definitions.hex_f0.hex_81.Def_RH1E6S16_D035_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem band_0282 : RS5.BandZeros ((60223466010 : ℝ) / 65536) ((60227855575 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0282.s0 RH1E6S16_0282.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0282.s0 RH1E6S16_0282.rest = RH1E6S16_0282.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0282.s0 :: RH1E6S16_0282.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0282.s0.t = ((60223466010 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0282.s0]
  have e1 : RH1E6S16_0282.sL.t = ((60227855575 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0282.sL]
  rw [e0, e1] at h
  exact h

theorem band_0283 : RS5.BandZeros ((60227855575 : ℝ) / 65536) ((60232259115 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0283.s0 RH1E6S16_0283.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0283.s0 RH1E6S16_0283.rest = RH1E6S16_0283.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0283.s0 :: RH1E6S16_0283.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0283.s0.t = ((60227855575 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0283.s0]
  have e1 : RH1E6S16_0283.sL.t = ((60232259115 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0283.sL]
  rw [e0, e1] at h
  exact h

theorem part_035_1 : RS5.BandZeros ((60223466010 : ℝ) / 65536) ((60232259115 : ℝ) / 65536) 254 := by
  have g0 := band_0282
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0283
  exact g1

end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((60223466010 : ℝ) / 65536) ((60232259115 : ℝ) / 65536) 254 := by
  apply RH1E6S16.part_035_1 <;> assumption
