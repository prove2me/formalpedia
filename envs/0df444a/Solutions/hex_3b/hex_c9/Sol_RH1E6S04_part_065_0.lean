-- Prove2me | solution 1 for RH1E6S04.part_065_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T10:50:33.672765+00:00
-- url     : https://prove2.me/submissions/3955aabf-34ae-49ff-90e6-f460432a9d79

import Definitions.hex_5b.hex_4e.Def_RH1E6S04_D065_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S04

theorem band_0520 : RS5.BandZeros ((22170625728 : ℝ) / 65536) ((22175416704 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S04_0520.s0 RH1E6S04_0520.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S04_0520.s0 RH1E6S04_0520.rest = RH1E6S04_0520.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S04_0520.s0 :: RH1E6S04_0520.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S04_0520.s0.t = ((22170625728 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0520.s0]
  have e1 : RH1E6S04_0520.sL.t = ((22175416704 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0520.sL]
  rw [e0, e1] at h
  exact h

theorem band_0521 : RS5.BandZeros ((22175416704 : ℝ) / 65536) ((22180226483 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S04_0521.s0 RH1E6S04_0521.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S04_0521.s0 RH1E6S04_0521.rest = RH1E6S04_0521.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S04_0521.s0 :: RH1E6S04_0521.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S04_0521.s0.t = ((22175416704 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0521.s0]
  have e1 : RH1E6S04_0521.sL.t = ((22180226483 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0521.sL]
  rw [e0, e1] at h
  exact h

theorem part_065_0 : RS5.BandZeros ((22170625728 : ℝ) / 65536) ((22180226483 : ℝ) / 65536) 254 := by
  have g0 := band_0520
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0521
  exact g1

end RH1E6S04
open RH1E6S04 in
theorem solution : RS5.BandZeros ((22170625728 : ℝ) / 65536) ((22180226483 : ℝ) / 65536) 254 := by
  apply RH1E6S04.part_065_0 <;> assumption
