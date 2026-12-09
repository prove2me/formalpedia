-- Prove2me | solution 1 for RH1E6S08.part_088_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T08:09:04.025175+00:00
-- url     : https://prove2.me/submissions/cb70198c-a935-4b43-9929-c084c2fb7726

import Definitions.hex_58.hex_23.Def_RH1E6S08_D088_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S08

theorem band_0708 : RS5.BandZeros ((36035115735 : ℝ) / 65536) ((36039706307 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0708.s0 RH1E6S08_0708.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0708.s0 RH1E6S08_0708.rest = RH1E6S08_0708.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0708.s0 :: RH1E6S08_0708.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0708.s0.t = ((36035115735 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0708.s0]
  have e1 : RH1E6S08_0708.sL.t = ((36039706307 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0708.sL]
  rw [e0, e1] at h
  exact h

theorem band_0709 : RS5.BandZeros ((36039706307 : ℝ) / 65536) ((36044302248 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0709.s0 RH1E6S08_0709.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0709.s0 RH1E6S08_0709.rest = RH1E6S08_0709.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0709.s0 :: RH1E6S08_0709.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0709.s0.t = ((36039706307 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0709.s0]
  have e1 : RH1E6S08_0709.sL.t = ((36044302248 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0709.sL]
  rw [e0, e1] at h
  exact h

theorem part_088_2 : RS5.BandZeros ((36035115735 : ℝ) / 65536) ((36044302248 : ℝ) / 65536) 254 := by
  have g0 := band_0708
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0709
  exact g1

end RH1E6S08
open RH1E6S08 in
theorem solution : RS5.BandZeros ((36035115735 : ℝ) / 65536) ((36044302248 : ℝ) / 65536) 254 := by
  apply RH1E6S08.part_088_2 <;> assumption
