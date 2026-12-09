-- Prove2me | solution 1 for RH1E6S04.part_015_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T08:58:09.616847+00:00
-- url     : https://prove2.me/submissions/6c061700-25e8-4068-82c6-d935465c84b8

import Definitions.hex_31.hex_f4.Def_RH1E6S04_D015_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S04

theorem band_0122 : RS5.BandZeros ((20252169422 : ℝ) / 65536) ((20257019587 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S04_0122.s0 RH1E6S04_0122.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S04_0122.s0 RH1E6S04_0122.rest = RH1E6S04_0122.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S04_0122.s0 :: RH1E6S04_0122.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S04_0122.s0.t = ((20252169422 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0122.s0]
  have e1 : RH1E6S04_0122.sL.t = ((20257019587 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0122.sL]
  rw [e0, e1] at h
  exact h

theorem band_0123 : RS5.BandZeros ((20257019587 : ℝ) / 65536) ((20261869645 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S04_0123.s0 RH1E6S04_0123.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S04_0123.s0 RH1E6S04_0123.rest = RH1E6S04_0123.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S04_0123.s0 :: RH1E6S04_0123.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S04_0123.s0.t = ((20257019587 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0123.s0]
  have e1 : RH1E6S04_0123.sL.t = ((20261869645 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0123.sL]
  rw [e0, e1] at h
  exact h

theorem part_015_1 : RS5.BandZeros ((20252169422 : ℝ) / 65536) ((20261869645 : ℝ) / 65536) 254 := by
  have g0 := band_0122
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0123
  exact g1

end RH1E6S04
open RH1E6S04 in
theorem solution : RS5.BandZeros ((20252169422 : ℝ) / 65536) ((20261869645 : ℝ) / 65536) 254 := by
  apply RH1E6S04.part_015_1 <;> assumption
