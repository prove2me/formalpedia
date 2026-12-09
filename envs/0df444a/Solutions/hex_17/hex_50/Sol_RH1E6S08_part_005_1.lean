-- Prove2me | solution 1 for RH1E6S08.part_005_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T04:11:38.177678+00:00
-- url     : https://prove2.me/submissions/1eee4991-3f0b-479f-93a6-e8babe911468

import Definitions.hex_9b.hex_b9.Def_RH1E6S08_D005_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S08

theorem band_0042 : RS5.BandZeros ((32962614247 : ℝ) / 65536) ((32967249829 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0042.s0 RH1E6S08_0042.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0042.s0 RH1E6S08_0042.rest = RH1E6S08_0042.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0042.s0 :: RH1E6S08_0042.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0042.s0.t = ((32962614247 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0042.s0]
  have e1 : RH1E6S08_0042.sL.t = ((32967249829 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0042.sL]
  rw [e0, e1] at h
  exact h

theorem band_0043 : RS5.BandZeros ((32967249829 : ℝ) / 65536) ((32971877222 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0043.s0 RH1E6S08_0043.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0043.s0 RH1E6S08_0043.rest = RH1E6S08_0043.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0043.s0 :: RH1E6S08_0043.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0043.s0.t = ((32967249829 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0043.s0]
  have e1 : RH1E6S08_0043.sL.t = ((32971877222 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0043.sL]
  rw [e0, e1] at h
  exact h

theorem part_005_1 : RS5.BandZeros ((32962614247 : ℝ) / 65536) ((32971877222 : ℝ) / 65536) 254 := by
  have g0 := band_0042
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0043
  exact g1

end RH1E6S08
open RH1E6S08 in
theorem solution : RS5.BandZeros ((32962614247 : ℝ) / 65536) ((32971877222 : ℝ) / 65536) 254 := by
  apply RH1E6S08.part_005_1 <;> assumption
