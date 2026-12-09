-- Prove2me | solution 1 for RH1E6S01.part_016_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-19T23:56:11.652188+00:00
-- url     : https://prove2.me/submissions/378464d0-d215-4b25-be60-4e783d730b0e

import Definitions.hex_56.hex_4d.Def_RH1E6S01_D016_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S01

theorem band_0132 : RS5.BandZeros ((10512891630 : ℝ) / 65536) ((10518044963 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S01_0132.s0 RH1E6S01_0132.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S01_0132.s0 RH1E6S01_0132.rest = RH1E6S01_0132.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S01_0132.s0 :: RH1E6S01_0132.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S01_0132.s0.t = ((10512891630 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0132.s0]
  have e1 : RH1E6S01_0132.sL.t = ((10518044963 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0132.sL]
  rw [e0, e1] at h
  exact h

theorem band_0133 : RS5.BandZeros ((10518044963 : ℝ) / 65536) ((10523177759 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S01_0133.s0 RH1E6S01_0133.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S01_0133.s0 RH1E6S01_0133.rest = RH1E6S01_0133.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S01_0133.s0 :: RH1E6S01_0133.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S01_0133.s0.t = ((10518044963 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0133.s0]
  have e1 : RH1E6S01_0133.sL.t = ((10523177759 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0133.sL]
  rw [e0, e1] at h
  exact h

theorem part_016_2 : RS5.BandZeros ((10512891630 : ℝ) / 65536) ((10523177759 : ℝ) / 65536) 254 := by
  have g0 := band_0132
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0133
  exact g1

end RH1E6S01
open RH1E6S01 in
theorem solution : RS5.BandZeros ((10512891630 : ℝ) / 65536) ((10523177759 : ℝ) / 65536) 254 := by
  apply RH1E6S01.part_016_2 <;> assumption
