-- Prove2me | solution 1 for RH1E6S10.part_075_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T02:21:31.725809+00:00
-- url     : https://prove2.me/submissions/f766207a-2264-48d8-bb8b-b1131e10196d

import Definitions.hex_b5.hex_d2.Def_RH1E6S10_D075_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S10

theorem band_0604 : RS5.BandZeros ((42068032409 : ℝ) / 65536) ((42072584132 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S10_0604.s0 RH1E6S10_0604.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S10_0604.s0 RH1E6S10_0604.rest = RH1E6S10_0604.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S10_0604.s0 :: RH1E6S10_0604.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S10_0604.s0.t = ((42068032409 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0604.s0]
  have e1 : RH1E6S10_0604.sL.t = ((42072584132 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0604.sL]
  rw [e0, e1] at h
  exact h

theorem band_0605 : RS5.BandZeros ((42072584132 : ℝ) / 65536) ((42077117963 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S10_0605.s0 RH1E6S10_0605.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S10_0605.s0 RH1E6S10_0605.rest = RH1E6S10_0605.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S10_0605.s0 :: RH1E6S10_0605.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S10_0605.s0.t = ((42072584132 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0605.s0]
  have e1 : RH1E6S10_0605.sL.t = ((42077117963 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0605.sL]
  rw [e0, e1] at h
  exact h

theorem part_075_2 : RS5.BandZeros ((42068032409 : ℝ) / 65536) ((42077117963 : ℝ) / 65536) 254 := by
  have g0 := band_0604
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0605
  exact g1

end RH1E6S10
open RH1E6S10 in
theorem solution : RS5.BandZeros ((42068032409 : ℝ) / 65536) ((42077117963 : ℝ) / 65536) 254 := by
  apply RH1E6S10.part_075_2 <;> assumption
