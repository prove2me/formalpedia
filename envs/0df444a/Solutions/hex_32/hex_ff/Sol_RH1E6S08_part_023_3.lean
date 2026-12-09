-- Prove2me | solution 1 for RH1E6S08.part_023_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T05:00:08.404069+00:00
-- url     : https://prove2.me/submissions/75c83156-5c6b-44ad-9c06-071ffc3e8d85

import Definitions.hex_10.hex_e7.Def_RH1E6S08_D023_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S08

theorem band_0190 : RS5.BandZeros ((33647505137 : ℝ) / 65536) ((33652124618 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0190.s0 RH1E6S08_0190.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0190.s0 RH1E6S08_0190.rest = RH1E6S08_0190.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0190.s0 :: RH1E6S08_0190.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0190.s0.t = ((33647505137 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0190.s0]
  have e1 : RH1E6S08_0190.sL.t = ((33652124618 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0190.sL]
  rw [e0, e1] at h
  exact h

theorem band_0191 : RS5.BandZeros ((33652124618 : ℝ) / 65536) ((33656738855 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0191.s0 RH1E6S08_0191.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0191.s0 RH1E6S08_0191.rest = RH1E6S08_0191.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0191.s0 :: RH1E6S08_0191.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0191.s0.t = ((33652124618 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0191.s0]
  have e1 : RH1E6S08_0191.sL.t = ((33656738855 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0191.sL]
  rw [e0, e1] at h
  exact h

theorem part_023_3 : RS5.BandZeros ((33647505137 : ℝ) / 65536) ((33656738855 : ℝ) / 65536) 254 := by
  have g0 := band_0190
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0191
  exact g1

end RH1E6S08
open RH1E6S08 in
theorem solution : RS5.BandZeros ((33647505137 : ℝ) / 65536) ((33656738855 : ℝ) / 65536) 254 := by
  apply RH1E6S08.part_023_3 <;> assumption
