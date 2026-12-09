-- Prove2me | solution 1 for RH1E6S08.part_057_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T06:43:28.168852+00:00
-- url     : https://prove2.me/submissions/bae7d18c-d765-4b67-b161-d3dddd07acef

import Definitions.hex_32.hex_02.Def_RH1E6S08_D057_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S08

theorem band_0456 : RS5.BandZeros ((34875381256 : ℝ) / 65536) ((34879983559 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0456.s0 RH1E6S08_0456.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0456.s0 RH1E6S08_0456.rest = RH1E6S08_0456.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0456.s0 :: RH1E6S08_0456.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0456.s0.t = ((34875381256 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0456.s0]
  have e1 : RH1E6S08_0456.sL.t = ((34879983559 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0456.sL]
  rw [e0, e1] at h
  exact h

theorem band_0457 : RS5.BandZeros ((34879983559 : ℝ) / 65536) ((34884573887 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0457.s0 RH1E6S08_0457.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0457.s0 RH1E6S08_0457.rest = RH1E6S08_0457.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0457.s0 :: RH1E6S08_0457.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0457.s0.t = ((34879983559 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0457.s0]
  have e1 : RH1E6S08_0457.sL.t = ((34884573887 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0457.sL]
  rw [e0, e1] at h
  exact h

theorem part_057_0 : RS5.BandZeros ((34875381256 : ℝ) / 65536) ((34884573887 : ℝ) / 65536) 254 := by
  have g0 := band_0456
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0457
  exact g1

end RH1E6S08
open RH1E6S08 in
theorem solution : RS5.BandZeros ((34875381256 : ℝ) / 65536) ((34884573887 : ℝ) / 65536) 254 := by
  apply RH1E6S08.part_057_0 <;> assumption
