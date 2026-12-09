-- Prove2me | solution 1 for RH1E6S13.part_062_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T00:28:15.010142+00:00
-- url     : https://prove2.me/submissions/54266170-25dd-4e0f-97a3-1593a47c45ef

import Definitions.hex_15.hex_ec.Def_RH1E6S13_D062_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem band_0498 : RS5.BandZeros ((51375587120 : ℝ) / 65536) ((51380026225 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S13_0498.s0 RH1E6S13_0498.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S13_0498.s0 RH1E6S13_0498.rest = RH1E6S13_0498.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S13_0498.s0 :: RH1E6S13_0498.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S13_0498.s0.t = ((51375587120 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0498.s0]
  have e1 : RH1E6S13_0498.sL.t = ((51380026225 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0498.sL]
  rw [e0, e1] at h
  exact h

theorem band_0499 : RS5.BandZeros ((51380026225 : ℝ) / 65536) ((51384509161 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S13_0499.s0 RH1E6S13_0499.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S13_0499.s0 RH1E6S13_0499.rest = RH1E6S13_0499.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S13_0499.s0 :: RH1E6S13_0499.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S13_0499.s0.t = ((51380026225 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0499.s0]
  have e1 : RH1E6S13_0499.sL.t = ((51384509161 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0499.sL]
  rw [e0, e1] at h
  exact h

theorem part_062_1 : RS5.BandZeros ((51375587120 : ℝ) / 65536) ((51384509161 : ℝ) / 65536) 254 := by
  have g0 := band_0498
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0499
  exact g1

end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((51375587120 : ℝ) / 65536) ((51384509161 : ℝ) / 65536) 254 := by
  apply RH1E6S13.part_062_1 <;> assumption
