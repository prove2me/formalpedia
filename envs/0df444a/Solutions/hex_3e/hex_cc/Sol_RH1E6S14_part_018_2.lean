-- Prove2me | solution 1 for RH1E6S14.part_018_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T03:29:42.260376+00:00
-- url     : https://prove2.me/submissions/7a6036ac-5309-48d7-8c94-7afff0b7049b

import Definitions.hex_08.hex_f9.Def_RH1E6S14_D018_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S14

theorem band_0148 : RS5.BandZeros ((53086898346 : ℝ) / 65536) ((53091341738 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S14_0148.s0 RH1E6S14_0148.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S14_0148.s0 RH1E6S14_0148.rest = RH1E6S14_0148.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S14_0148.s0 :: RH1E6S14_0148.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S14_0148.s0.t = ((53086898346 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0148.s0]
  have e1 : RH1E6S14_0148.sL.t = ((53091341738 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0148.sL]
  rw [e0, e1] at h
  exact h

theorem band_0149 : RS5.BandZeros ((53091341738 : ℝ) / 65536) ((53095784287 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S14_0149.s0 RH1E6S14_0149.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S14_0149.s0 RH1E6S14_0149.rest = RH1E6S14_0149.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S14_0149.s0 :: RH1E6S14_0149.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S14_0149.s0.t = ((53091341738 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0149.s0]
  have e1 : RH1E6S14_0149.sL.t = ((53095784287 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0149.sL]
  rw [e0, e1] at h
  exact h

theorem part_018_2 : RS5.BandZeros ((53086898346 : ℝ) / 65536) ((53095784287 : ℝ) / 65536) 254 := by
  have g0 := band_0148
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0149
  exact g1

end RH1E6S14
open RH1E6S14 in
theorem solution : RS5.BandZeros ((53086898346 : ℝ) / 65536) ((53095784287 : ℝ) / 65536) 254 := by
  apply RH1E6S14.part_018_2 <;> assumption
