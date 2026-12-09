-- Prove2me | solution 1 for RH1E6S17.part_035_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T21:32:40.527838+00:00
-- url     : https://prove2.me/submissions/9fdb33cf-8191-4250-906a-5326450fe228

import Definitions.hex_40.hex_61.Def_RH1E6S17_D035_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S17

theorem band_0284 : RS5.BandZeros ((63503462001 : ℝ) / 65536) ((63507839591 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S17_0284.s0 RH1E6S17_0284.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S17_0284.s0 RH1E6S17_0284.rest = RH1E6S17_0284.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S17_0284.s0 :: RH1E6S17_0284.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S17_0284.s0.t = ((63503462001 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0284.s0]
  have e1 : RH1E6S17_0284.sL.t = ((63507839591 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0284.sL]
  rw [e0, e1] at h
  exact h

theorem band_0285 : RS5.BandZeros ((63507839591 : ℝ) / 65536) ((63512243008 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S17_0285.s0 RH1E6S17_0285.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S17_0285.s0 RH1E6S17_0285.rest = RH1E6S17_0285.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S17_0285.s0 :: RH1E6S17_0285.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S17_0285.s0.t = ((63507839591 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0285.s0]
  have e1 : RH1E6S17_0285.sL.t = ((63512243008 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0285.sL]
  rw [e0, e1] at h
  exact h

theorem part_035_2 : RS5.BandZeros ((63503462001 : ℝ) / 65536) ((63512243008 : ℝ) / 65536) 254 := by
  have g0 := band_0284
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0285
  exact g1

end RH1E6S17
open RH1E6S17 in
theorem solution : RS5.BandZeros ((63503462001 : ℝ) / 65536) ((63512243008 : ℝ) / 65536) 254 := by
  apply RH1E6S17.part_035_2 <;> assumption
