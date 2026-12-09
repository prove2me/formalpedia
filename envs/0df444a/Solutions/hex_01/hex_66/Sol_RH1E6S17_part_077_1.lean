-- Prove2me | solution 1 for RH1E6S17.part_077_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T23:55:54.899491+00:00
-- url     : https://prove2.me/submissions/6ecb28c0-f1d4-45fc-9780-6587ae77e03f

import Definitions.hex_8d.hex_42.Def_RH1E6S17_D077_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S17

theorem band_0618 : RS5.BandZeros ((64964202859 : ℝ) / 65536) ((64968554929 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S17_0618.s0 RH1E6S17_0618.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S17_0618.s0 RH1E6S17_0618.rest = RH1E6S17_0618.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S17_0618.s0 :: RH1E6S17_0618.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S17_0618.s0.t = ((64964202859 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0618.s0]
  have e1 : RH1E6S17_0618.sL.t = ((64968554929 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0618.sL]
  rw [e0, e1] at h
  exact h

theorem band_0619 : RS5.BandZeros ((64968554929 : ℝ) / 65536) ((64972941379 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S17_0619.s0 RH1E6S17_0619.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S17_0619.s0 RH1E6S17_0619.rest = RH1E6S17_0619.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S17_0619.s0 :: RH1E6S17_0619.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S17_0619.s0.t = ((64968554929 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0619.s0]
  have e1 : RH1E6S17_0619.sL.t = ((64972941379 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0619.sL]
  rw [e0, e1] at h
  exact h

theorem part_077_1 : RS5.BandZeros ((64964202859 : ℝ) / 65536) ((64972941379 : ℝ) / 65536) 254 := by
  have g0 := band_0618
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0619
  exact g1

end RH1E6S17
open RH1E6S17 in
theorem solution : RS5.BandZeros ((64964202859 : ℝ) / 65536) ((64972941379 : ℝ) / 65536) 254 := by
  apply RH1E6S17.part_077_1 <;> assumption
