-- Prove2me | solution 1 for RH1E6S11.part_014_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T03:43:04.124154+00:00
-- url     : https://prove2.me/submissions/3734d6da-8102-4b25-873c-69df6856eee3

import Definitions.hex_98.hex_a0.Def_RH1E6S11_D014_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S11

theorem band_0116 : RS5.BandZeros ((43123478941 : ℝ) / 65536) ((43128012002 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S11_0116.s0 RH1E6S11_0116.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S11_0116.s0 RH1E6S11_0116.rest = RH1E6S11_0116.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S11_0116.s0 :: RH1E6S11_0116.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S11_0116.s0.t = ((43123478941 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0116.s0]
  have e1 : RH1E6S11_0116.sL.t = ((43128012002 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0116.sL]
  rw [e0, e1] at h
  exact h

theorem band_0117 : RS5.BandZeros ((43128012002 : ℝ) / 65536) ((43132527210 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S11_0117.s0 RH1E6S11_0117.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S11_0117.s0 RH1E6S11_0117.rest = RH1E6S11_0117.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S11_0117.s0 :: RH1E6S11_0117.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S11_0117.s0.t = ((43128012002 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0117.s0]
  have e1 : RH1E6S11_0117.sL.t = ((43132527210 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0117.sL]
  rw [e0, e1] at h
  exact h

theorem part_014_2 : RS5.BandZeros ((43123478941 : ℝ) / 65536) ((43132527210 : ℝ) / 65536) 254 := by
  have g0 := band_0116
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0117
  exact g1

end RH1E6S11
open RH1E6S11 in
theorem solution : RS5.BandZeros ((43123478941 : ℝ) / 65536) ((43132527210 : ℝ) / 65536) 254 := by
  apply RH1E6S11.part_014_2 <;> assumption
