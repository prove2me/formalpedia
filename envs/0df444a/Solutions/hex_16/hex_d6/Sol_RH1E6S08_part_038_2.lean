-- Prove2me | solution 1 for RH1E6S08.part_038_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T05:49:17.690247+00:00
-- url     : https://prove2.me/submissions/03ffcf07-ae18-4e4d-b67f-b86afad2d8d2

import Definitions.hex_69.hex_b0.Def_RH1E6S08_D038_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S08

theorem band_0308 : RS5.BandZeros ((34192685768 : ℝ) / 65536) ((34197296171 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0308.s0 RH1E6S08_0308.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0308.s0 RH1E6S08_0308.rest = RH1E6S08_0308.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0308.s0 :: RH1E6S08_0308.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0308.s0.t = ((34192685768 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0308.s0]
  have e1 : RH1E6S08_0308.sL.t = ((34197296171 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0308.sL]
  rw [e0, e1] at h
  exact h

theorem band_0309 : RS5.BandZeros ((34197296171 : ℝ) / 65536) ((34201908833 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0309.s0 RH1E6S08_0309.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0309.s0 RH1E6S08_0309.rest = RH1E6S08_0309.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0309.s0 :: RH1E6S08_0309.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0309.s0.t = ((34197296171 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0309.s0]
  have e1 : RH1E6S08_0309.sL.t = ((34201908833 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0309.sL]
  rw [e0, e1] at h
  exact h

theorem part_038_2 : RS5.BandZeros ((34192685768 : ℝ) / 65536) ((34201908833 : ℝ) / 65536) 254 := by
  have g0 := band_0308
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0309
  exact g1

end RH1E6S08
open RH1E6S08 in
theorem solution : RS5.BandZeros ((34192685768 : ℝ) / 65536) ((34201908833 : ℝ) / 65536) 254 := by
  apply RH1E6S08.part_038_2 <;> assumption
