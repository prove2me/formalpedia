-- Prove2me | solution 1 for RH1E6S08.part_067_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T07:11:01.417061+00:00
-- url     : https://prove2.me/submissions/1d31796c-e155-49a9-96f6-51c7949eb2b9

import Definitions.hex_58.hex_b6.Def_RH1E6S08_D067_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S08

theorem band_0538 : RS5.BandZeros ((35253136058 : ℝ) / 65536) ((35257722350 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0538.s0 RH1E6S08_0538.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0538.s0 RH1E6S08_0538.rest = RH1E6S08_0538.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0538.s0 :: RH1E6S08_0538.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0538.s0.t = ((35253136058 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0538.s0]
  have e1 : RH1E6S08_0538.sL.t = ((35257722350 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0538.sL]
  rw [e0, e1] at h
  exact h

theorem band_0539 : RS5.BandZeros ((35257722350 : ℝ) / 65536) ((35262323748 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0539.s0 RH1E6S08_0539.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0539.s0 RH1E6S08_0539.rest = RH1E6S08_0539.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0539.s0 :: RH1E6S08_0539.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0539.s0.t = ((35257722350 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0539.s0]
  have e1 : RH1E6S08_0539.sL.t = ((35262323748 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0539.sL]
  rw [e0, e1] at h
  exact h

theorem part_067_1 : RS5.BandZeros ((35253136058 : ℝ) / 65536) ((35262323748 : ℝ) / 65536) 254 := by
  have g0 := band_0538
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0539
  exact g1

end RH1E6S08
open RH1E6S08 in
theorem solution : RS5.BandZeros ((35253136058 : ℝ) / 65536) ((35262323748 : ℝ) / 65536) 254 := by
  apply RH1E6S08.part_067_1 <;> assumption
