-- Prove2me | solution 1 for RH1E6S16.part_006_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T14:14:37.794146+00:00
-- url     : https://prove2.me/submissions/1508f942-45f2-4df7-b3ab-7b63ec30a5b8

import Definitions.hex_79.hex_46.Def_RH1E6S16_D006_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem band_0050 : RS5.BandZeros ((59202596065 : ℝ) / 65536) ((59207001487 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0050.s0 RH1E6S16_0050.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0050.s0 RH1E6S16_0050.rest = RH1E6S16_0050.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0050.s0 :: RH1E6S16_0050.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0050.s0.t = ((59202596065 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0050.s0]
  have e1 : RH1E6S16_0050.sL.t = ((59207001487 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0050.sL]
  rw [e0, e1] at h
  exact h

theorem band_0051 : RS5.BandZeros ((59207001487 : ℝ) / 65536) ((59211411658 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0051.s0 RH1E6S16_0051.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0051.s0 RH1E6S16_0051.rest = RH1E6S16_0051.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0051.s0 :: RH1E6S16_0051.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0051.s0.t = ((59207001487 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0051.s0]
  have e1 : RH1E6S16_0051.sL.t = ((59211411658 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0051.sL]
  rw [e0, e1] at h
  exact h

theorem part_006_1 : RS5.BandZeros ((59202596065 : ℝ) / 65536) ((59211411658 : ℝ) / 65536) 254 := by
  have g0 := band_0050
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0051
  exact g1

end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((59202596065 : ℝ) / 65536) ((59211411658 : ℝ) / 65536) 254 := by
  apply RH1E6S16.part_006_1 <;> assumption
