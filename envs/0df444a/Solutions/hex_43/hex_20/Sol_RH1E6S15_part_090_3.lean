-- Prove2me | solution 1 for RH1E6S15.part_090_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T13:38:58.999488+00:00
-- url     : https://prove2.me/submissions/680088ef-ec46-4225-b885-020c0b1fbb7e

import Definitions.hex_c6.hex_2e.Def_RH1E6S15_D090_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S15

theorem band_0726 : RS5.BandZeros ((58911289882 : ℝ) / 65536) ((58915680983 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S15_0726.s0 RH1E6S15_0726.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S15_0726.s0 RH1E6S15_0726.rest = RH1E6S15_0726.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S15_0726.s0 :: RH1E6S15_0726.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S15_0726.s0.t = ((58911289882 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S15_0726.s0]
  have e1 : RH1E6S15_0726.sL.t = ((58915680983 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S15_0726.sL]
  rw [e0, e1] at h
  exact h

theorem band_0727 : RS5.BandZeros ((58915680983 : ℝ) / 65536) ((58920104777 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S15_0727.s0 RH1E6S15_0727.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S15_0727.s0 RH1E6S15_0727.rest = RH1E6S15_0727.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S15_0727.s0 :: RH1E6S15_0727.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S15_0727.s0.t = ((58915680983 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S15_0727.s0]
  have e1 : RH1E6S15_0727.sL.t = ((58920104777 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S15_0727.sL]
  rw [e0, e1] at h
  exact h

theorem part_090_3 : RS5.BandZeros ((58911289882 : ℝ) / 65536) ((58920104777 : ℝ) / 65536) 254 := by
  have g0 := band_0726
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0727
  exact g1

end RH1E6S15
open RH1E6S15 in
theorem solution : RS5.BandZeros ((58911289882 : ℝ) / 65536) ((58920104777 : ℝ) / 65536) 254 := by
  apply RH1E6S15.part_090_3 <;> assumption
