-- Prove2me | solution 1 for RH1E6S14.part_088_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T07:28:49.482818+00:00
-- url     : https://prove2.me/submissions/2f8788be-8435-415c-a86e-15ad769533be

import Definitions.hex_1f.hex_2b.Def_RH1E6S14_D088_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S14

theorem band_0706 : RS5.BandZeros ((55561963275 : ℝ) / 65536) ((55566380363 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S14_0706.s0 RH1E6S14_0706.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S14_0706.s0 RH1E6S14_0706.rest = RH1E6S14_0706.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S14_0706.s0 :: RH1E6S14_0706.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S14_0706.s0.t = ((55561963275 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0706.s0]
  have e1 : RH1E6S14_0706.sL.t = ((55566380363 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0706.sL]
  rw [e0, e1] at h
  exact h

theorem band_0707 : RS5.BandZeros ((55566380363 : ℝ) / 65536) ((55570822209 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S14_0707.s0 RH1E6S14_0707.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S14_0707.s0 RH1E6S14_0707.rest = RH1E6S14_0707.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S14_0707.s0 :: RH1E6S14_0707.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S14_0707.s0.t = ((55566380363 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0707.s0]
  have e1 : RH1E6S14_0707.sL.t = ((55570822209 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0707.sL]
  rw [e0, e1] at h
  exact h

theorem part_088_1 : RS5.BandZeros ((55561963275 : ℝ) / 65536) ((55570822209 : ℝ) / 65536) 254 := by
  have g0 := band_0706
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0707
  exact g1

end RH1E6S14
open RH1E6S14 in
theorem solution : RS5.BandZeros ((55561963275 : ℝ) / 65536) ((55570822209 : ℝ) / 65536) 254 := by
  apply RH1E6S14.part_088_1 <;> assumption
