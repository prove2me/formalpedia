-- Prove2me | solution 1 for RH1E6S08.part_075_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T07:30:37.465931+00:00
-- url     : https://prove2.me/submissions/c9e0b543-be44-46b5-84d1-77cc76983287

import Definitions.hex_a8.hex_56.Def_RH1E6S08_D075_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S08

theorem band_0600 : RS5.BandZeros ((35538484882 : ℝ) / 65536) ((35543084273 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0600.s0 RH1E6S08_0600.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0600.s0 RH1E6S08_0600.rest = RH1E6S08_0600.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0600.s0 :: RH1E6S08_0600.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0600.s0.t = ((35538484882 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0600.s0]
  have e1 : RH1E6S08_0600.sL.t = ((35543084273 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0600.sL]
  rw [e0, e1] at h
  exact h

theorem band_0601 : RS5.BandZeros ((35543084273 : ℝ) / 65536) ((35547689775 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0601.s0 RH1E6S08_0601.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0601.s0 RH1E6S08_0601.rest = RH1E6S08_0601.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0601.s0 :: RH1E6S08_0601.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0601.s0.t = ((35543084273 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0601.s0]
  have e1 : RH1E6S08_0601.sL.t = ((35547689775 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0601.sL]
  rw [e0, e1] at h
  exact h

theorem part_075_0 : RS5.BandZeros ((35538484882 : ℝ) / 65536) ((35547689775 : ℝ) / 65536) 254 := by
  have g0 := band_0600
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0601
  exact g1

end RH1E6S08
open RH1E6S08 in
theorem solution : RS5.BandZeros ((35538484882 : ℝ) / 65536) ((35547689775 : ℝ) / 65536) 254 := by
  apply RH1E6S08.part_075_0 <;> assumption
