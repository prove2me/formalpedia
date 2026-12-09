-- Prove2me | solution 1 for RH1E6S10.part_001_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T17:00:09.437923+00:00
-- url     : https://prove2.me/submissions/a2203fb6-0c33-4088-bd62-d8ab3065e08e

import Definitions.hex_b2.hex_a1.Def_RH1E6S10_D001_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S10

theorem band_0012 : RS5.BandZeros ((39376327298 : ℝ) / 65536) ((39380905264 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S10_0012.s0 RH1E6S10_0012.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S10_0012.s0 RH1E6S10_0012.rest = RH1E6S10_0012.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S10_0012.s0 :: RH1E6S10_0012.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S10_0012.s0.t = ((39376327298 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0012.s0]
  have e1 : RH1E6S10_0012.sL.t = ((39380905264 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0012.sL]
  rw [e0, e1] at h
  exact h

theorem band_0013 : RS5.BandZeros ((39380905264 : ℝ) / 65536) ((39385483183 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S10_0013.s0 RH1E6S10_0013.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S10_0013.s0 RH1E6S10_0013.rest = RH1E6S10_0013.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S10_0013.s0 :: RH1E6S10_0013.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S10_0013.s0.t = ((39380905264 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0013.s0]
  have e1 : RH1E6S10_0013.sL.t = ((39385483183 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0013.sL]
  rw [e0, e1] at h
  exact h

theorem part_001_2 : RS5.BandZeros ((39376327298 : ℝ) / 65536) ((39385483183 : ℝ) / 65536) 254 := by
  have g0 := band_0012
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0013
  exact g1

end RH1E6S10
open RH1E6S10 in
theorem solution : RS5.BandZeros ((39376327298 : ℝ) / 65536) ((39385483183 : ℝ) / 65536) 254 := by
  apply RH1E6S10.part_001_2 <;> assumption
