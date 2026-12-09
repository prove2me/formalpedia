-- Prove2me | solution 1 for RH1E6S13.part_090_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T02:19:37.703768+00:00
-- url     : https://prove2.me/submissions/bf43290e-2956-4228-b210-0998c6f76793

import Definitions.hex_fe.hex_9f.Def_RH1E6S13_D090_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem band_0722 : RS5.BandZeros ((52373060521 : ℝ) / 65536) ((52377492363 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S13_0722.s0 RH1E6S13_0722.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S13_0722.s0 RH1E6S13_0722.rest = RH1E6S13_0722.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S13_0722.s0 :: RH1E6S13_0722.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S13_0722.s0.t = ((52373060521 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0722.s0]
  have e1 : RH1E6S13_0722.sL.t = ((52377492363 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0722.sL]
  rw [e0, e1] at h
  exact h

theorem band_0723 : RS5.BandZeros ((52377492363 : ℝ) / 65536) ((52381950448 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S13_0723.s0 RH1E6S13_0723.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S13_0723.s0 RH1E6S13_0723.rest = RH1E6S13_0723.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S13_0723.s0 :: RH1E6S13_0723.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S13_0723.s0.t = ((52377492363 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0723.s0]
  have e1 : RH1E6S13_0723.sL.t = ((52381950448 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0723.sL]
  rw [e0, e1] at h
  exact h

theorem part_090_1 : RS5.BandZeros ((52373060521 : ℝ) / 65536) ((52381950448 : ℝ) / 65536) 254 := by
  have g0 := band_0722
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0723
  exact g1

end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((52373060521 : ℝ) / 65536) ((52381950448 : ℝ) / 65536) 254 := by
  apply RH1E6S13.part_090_1 <;> assumption
