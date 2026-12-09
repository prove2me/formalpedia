-- Prove2me | solution 1 for RH1E6S02.part_053_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T04:01:17.877015+00:00
-- url     : https://prove2.me/submissions/5bfb691b-22c7-4a1a-af53-50b4a1bba389

import Definitions.hex_7b.hex_60.Def_RH1E6S02_D053_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S02

theorem band_0424 : RS5.BandZeros ((15230040015 : ℝ) / 65536) ((15235015877 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S02_0424.s0 RH1E6S02_0424.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S02_0424.s0 RH1E6S02_0424.rest = RH1E6S02_0424.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S02_0424.s0 :: RH1E6S02_0424.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S02_0424.s0.t = ((15230040015 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S02_0424.s0]
  have e1 : RH1E6S02_0424.sL.t = ((15235015877 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S02_0424.sL]
  rw [e0, e1] at h
  exact h

theorem band_0425 : RS5.BandZeros ((15235015877 : ℝ) / 65536) ((15239992642 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S02_0425.s0 RH1E6S02_0425.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S02_0425.s0 RH1E6S02_0425.rest = RH1E6S02_0425.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S02_0425.s0 :: RH1E6S02_0425.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S02_0425.s0.t = ((15235015877 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S02_0425.s0]
  have e1 : RH1E6S02_0425.sL.t = ((15239992642 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S02_0425.sL]
  rw [e0, e1] at h
  exact h

theorem part_053_0 : RS5.BandZeros ((15230040015 : ℝ) / 65536) ((15239992642 : ℝ) / 65536) 254 := by
  have g0 := band_0424
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0425
  exact g1

end RH1E6S02
open RH1E6S02 in
theorem solution : RS5.BandZeros ((15230040015 : ℝ) / 65536) ((15239992642 : ℝ) / 65536) 254 := by
  apply RH1E6S02.part_053_0 <;> assumption
