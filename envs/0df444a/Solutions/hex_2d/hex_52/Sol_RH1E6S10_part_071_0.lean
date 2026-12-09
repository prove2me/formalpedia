-- Prove2me | solution 1 for RH1E6S10.part_071_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T02:10:09.124119+00:00
-- url     : https://prove2.me/submissions/ad042433-d6d6-4186-a7c5-4f9e465e79c5

import Definitions.hex_ca.hex_a0.Def_RH1E6S10_D071_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S10

theorem band_0568 : RS5.BandZeros ((41904793624 : ℝ) / 65536) ((41909329026 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S10_0568.s0 RH1E6S10_0568.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S10_0568.s0 RH1E6S10_0568.rest = RH1E6S10_0568.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S10_0568.s0 :: RH1E6S10_0568.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S10_0568.s0.t = ((41904793624 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0568.s0]
  have e1 : RH1E6S10_0568.sL.t = ((41909329026 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0568.sL]
  rw [e0, e1] at h
  exact h

theorem band_0569 : RS5.BandZeros ((41909329026 : ℝ) / 65536) ((41913864386 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S10_0569.s0 RH1E6S10_0569.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S10_0569.s0 RH1E6S10_0569.rest = RH1E6S10_0569.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S10_0569.s0 :: RH1E6S10_0569.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S10_0569.s0.t = ((41909329026 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0569.s0]
  have e1 : RH1E6S10_0569.sL.t = ((41913864386 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0569.sL]
  rw [e0, e1] at h
  exact h

theorem part_071_0 : RS5.BandZeros ((41904793624 : ℝ) / 65536) ((41913864386 : ℝ) / 65536) 254 := by
  have g0 := band_0568
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0569
  exact g1

end RH1E6S10
open RH1E6S10 in
theorem solution : RS5.BandZeros ((41904793624 : ℝ) / 65536) ((41913864386 : ℝ) / 65536) 254 := by
  apply RH1E6S10.part_071_0 <;> assumption
