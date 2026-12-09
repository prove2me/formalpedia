-- Prove2me | solution 1 for RH1E6S00.part_028_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-19T21:42:37.097414+00:00
-- url     : https://prove2.me/submissions/b63dacd8-ebeb-41ff-96db-8fb0ef0564ff

import Definitions.hex_81.hex_e0.Def_RH1E6S00_D028_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S00

theorem band_0226 : RS5.BandZeros ((7764273693 : ℝ) / 65536) ((7769585616 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S00_0226.s0 RH1E6S00_0226.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S00_0226.s0 RH1E6S00_0226.rest = RH1E6S00_0226.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S00_0226.s0 :: RH1E6S00_0226.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S00_0226.s0.t = ((7764273693 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S00_0226.s0]
  have e1 : RH1E6S00_0226.sL.t = ((7769585616 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S00_0226.sL]
  rw [e0, e1] at h
  exact h

theorem band_0227 : RS5.BandZeros ((7769585616 : ℝ) / 65536) ((7774903706 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S00_0227.s0 RH1E6S00_0227.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S00_0227.s0 RH1E6S00_0227.rest = RH1E6S00_0227.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S00_0227.s0 :: RH1E6S00_0227.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S00_0227.s0.t = ((7769585616 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S00_0227.s0]
  have e1 : RH1E6S00_0227.sL.t = ((7774903706 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S00_0227.sL]
  rw [e0, e1] at h
  exact h

theorem part_028_1 : RS5.BandZeros ((7764273693 : ℝ) / 65536) ((7774903706 : ℝ) / 65536) 254 := by
  have g0 := band_0226
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0227
  exact g1

end RH1E6S00
open RH1E6S00 in
theorem solution : RS5.BandZeros ((7764273693 : ℝ) / 65536) ((7774903706 : ℝ) / 65536) 254 := by
  apply RH1E6S00.part_028_1 <;> assumption
