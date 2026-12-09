-- Prove2me | solution 1 for RH1E6S16.part_011_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T14:38:27.948488+00:00
-- url     : https://prove2.me/submissions/94c017b4-de52-422b-92c8-e4c498b46023

import Definitions.hex_f3.hex_0c.Def_RH1E6S16_D011_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem band_0094 : RS5.BandZeros ((59396312067 : ℝ) / 65536) ((59400732283 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0094.s0 RH1E6S16_0094.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0094.s0 RH1E6S16_0094.rest = RH1E6S16_0094.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0094.s0 :: RH1E6S16_0094.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0094.s0.t = ((59396312067 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0094.s0]
  have e1 : RH1E6S16_0094.sL.t = ((59400732283 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0094.sL]
  rw [e0, e1] at h
  exact h

theorem band_0095 : RS5.BandZeros ((59400732283 : ℝ) / 65536) ((59405126319 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0095.s0 RH1E6S16_0095.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0095.s0 RH1E6S16_0095.rest = RH1E6S16_0095.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0095.s0 :: RH1E6S16_0095.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0095.s0.t = ((59400732283 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0095.s0]
  have e1 : RH1E6S16_0095.sL.t = ((59405126319 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0095.sL]
  rw [e0, e1] at h
  exact h

theorem part_011_3 : RS5.BandZeros ((59396312067 : ℝ) / 65536) ((59405126319 : ℝ) / 65536) 254 := by
  have g0 := band_0094
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0095
  exact g1

end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((59396312067 : ℝ) / 65536) ((59405126319 : ℝ) / 65536) 254 := by
  apply RH1E6S16.part_011_3 <;> assumption
