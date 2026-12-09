-- Prove2me | solution 1 for RH1E6S01.part_030_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T00:22:12.435589+00:00
-- url     : https://prove2.me/submissions/1a582ac8-cef6-41f2-9441-7d891e771507

import Definitions.hex_76.hex_51.Def_RH1E6S01_D030_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S01

theorem band_0240 : RS5.BandZeros ((11068025071 : ℝ) / 65536) ((11073162504 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S01_0240.s0 RH1E6S01_0240.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S01_0240.s0 RH1E6S01_0240.rest = RH1E6S01_0240.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S01_0240.s0 :: RH1E6S01_0240.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S01_0240.s0.t = ((11068025071 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0240.s0]
  have e1 : RH1E6S01_0240.sL.t = ((11073162504 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0240.sL]
  rw [e0, e1] at h
  exact h

theorem band_0241 : RS5.BandZeros ((11073162504 : ℝ) / 65536) ((11078289610 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S01_0241.s0 RH1E6S01_0241.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S01_0241.s0 RH1E6S01_0241.rest = RH1E6S01_0241.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S01_0241.s0 :: RH1E6S01_0241.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S01_0241.s0.t = ((11073162504 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0241.s0]
  have e1 : RH1E6S01_0241.sL.t = ((11078289610 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0241.sL]
  rw [e0, e1] at h
  exact h

theorem part_030_0 : RS5.BandZeros ((11068025071 : ℝ) / 65536) ((11078289610 : ℝ) / 65536) 254 := by
  have g0 := band_0240
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0241
  exact g1

end RH1E6S01
open RH1E6S01 in
theorem solution : RS5.BandZeros ((11068025071 : ℝ) / 65536) ((11078289610 : ℝ) / 65536) 254 := by
  apply RH1E6S01.part_030_0 <;> assumption
