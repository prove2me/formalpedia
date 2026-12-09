-- Prove2me | solution 1 for RH1E6S08.part_013_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T04:34:46.763658+00:00
-- url     : https://prove2.me/submissions/7f17ee83-fd1f-4605-866b-0b6b488ec22e

import Definitions.hex_3f.hex_95.Def_RH1E6S08_D013_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S08

theorem band_0110 : RS5.BandZeros ((33277455977 : ℝ) / 65536) ((33282093005 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0110.s0 RH1E6S08_0110.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0110.s0 RH1E6S08_0110.rest = RH1E6S08_0110.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0110.s0 :: RH1E6S08_0110.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0110.s0.t = ((33277455977 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0110.s0]
  have e1 : RH1E6S08_0110.sL.t = ((33282093005 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0110.sL]
  rw [e0, e1] at h
  exact h

theorem band_0111 : RS5.BandZeros ((33282093005 : ℝ) / 65536) ((33286703339 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0111.s0 RH1E6S08_0111.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0111.s0 RH1E6S08_0111.rest = RH1E6S08_0111.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0111.s0 :: RH1E6S08_0111.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0111.s0.t = ((33282093005 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0111.s0]
  have e1 : RH1E6S08_0111.sL.t = ((33286703339 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0111.sL]
  rw [e0, e1] at h
  exact h

theorem part_013_3 : RS5.BandZeros ((33277455977 : ℝ) / 65536) ((33286703339 : ℝ) / 65536) 254 := by
  have g0 := band_0110
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0111
  exact g1

end RH1E6S08
open RH1E6S08 in
theorem solution : RS5.BandZeros ((33277455977 : ℝ) / 65536) ((33286703339 : ℝ) / 65536) 254 := by
  apply RH1E6S08.part_013_3 <;> assumption
