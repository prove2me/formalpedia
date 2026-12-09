-- Prove2me | solution 1 for RH1E6S07.part_046_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T01:04:50.938895+00:00
-- url     : https://prove2.me/submissions/5ffbfca5-59c7-444c-a674-a5b61b24b1f8

import Definitions.hex_d9.hex_db.Def_RH1E6S07_D046_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S07

theorem band_0368 : RS5.BandZeros ((31208293885 : ℝ) / 65536) ((31212950967 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S07_0368.s0 RH1E6S07_0368.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S07_0368.s0 RH1E6S07_0368.rest = RH1E6S07_0368.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S07_0368.s0 :: RH1E6S07_0368.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S07_0368.s0.t = ((31208293885 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0368.s0]
  have e1 : RH1E6S07_0368.sL.t = ((31212950967 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0368.sL]
  rw [e0, e1] at h
  exact h

theorem band_0369 : RS5.BandZeros ((31212950967 : ℝ) / 65536) ((31217614426 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S07_0369.s0 RH1E6S07_0369.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S07_0369.s0 RH1E6S07_0369.rest = RH1E6S07_0369.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S07_0369.s0 :: RH1E6S07_0369.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S07_0369.s0.t = ((31212950967 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0369.s0]
  have e1 : RH1E6S07_0369.sL.t = ((31217614426 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0369.sL]
  rw [e0, e1] at h
  exact h

theorem part_046_0 : RS5.BandZeros ((31208293885 : ℝ) / 65536) ((31217614426 : ℝ) / 65536) 254 := by
  have g0 := band_0368
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0369
  exact g1

end RH1E6S07
open RH1E6S07 in
theorem solution : RS5.BandZeros ((31208293885 : ℝ) / 65536) ((31217614426 : ℝ) / 65536) 254 := by
  apply RH1E6S07.part_046_0 <;> assumption
