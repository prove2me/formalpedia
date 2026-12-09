-- Prove2me | solution 1 for RH1E6S16.part_062_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T17:53:37.162068+00:00
-- url     : https://prove2.me/submissions/0134ac88-030a-491f-95f6-0199b78d9874

import Definitions.hex_75.hex_e4.Def_RH1E6S16_D062_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem band_0498 : RS5.BandZeros ((61172611505 : ℝ) / 65536) ((61177006464 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0498.s0 RH1E6S16_0498.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0498.s0 RH1E6S16_0498.rest = RH1E6S16_0498.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0498.s0 :: RH1E6S16_0498.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0498.s0.t = ((61172611505 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0498.s0]
  have e1 : RH1E6S16_0498.sL.t = ((61177006464 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0498.sL]
  rw [e0, e1] at h
  exact h

theorem band_0499 : RS5.BandZeros ((61177006464 : ℝ) / 65536) ((61181389129 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0499.s0 RH1E6S16_0499.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0499.s0 RH1E6S16_0499.rest = RH1E6S16_0499.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0499.s0 :: RH1E6S16_0499.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0499.s0.t = ((61177006464 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0499.s0]
  have e1 : RH1E6S16_0499.sL.t = ((61181389129 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0499.sL]
  rw [e0, e1] at h
  exact h

theorem part_062_1 : RS5.BandZeros ((61172611505 : ℝ) / 65536) ((61181389129 : ℝ) / 65536) 254 := by
  have g0 := band_0498
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0499
  exact g1

end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((61172611505 : ℝ) / 65536) ((61181389129 : ℝ) / 65536) 254 := by
  apply RH1E6S16.part_062_1 <;> assumption
