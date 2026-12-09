-- Prove2me | solution 1 for RH1E6S16.part_045_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T16:46:09.444796+00:00
-- url     : https://prove2.me/submissions/586168e7-0e6d-4204-aff1-380b2d0965a8

import Definitions.hex_a4.hex_57.Def_RH1E6S16_D045_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem band_0366 : RS5.BandZeros ((60592708238 : ℝ) / 65536) ((60597129042 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0366.s0 RH1E6S16_0366.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0366.s0 RH1E6S16_0366.rest = RH1E6S16_0366.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0366.s0 :: RH1E6S16_0366.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0366.s0.t = ((60592708238 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0366.s0]
  have e1 : RH1E6S16_0366.sL.t = ((60597129042 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0366.sL]
  rw [e0, e1] at h
  exact h

theorem band_0367 : RS5.BandZeros ((60597129042 : ℝ) / 65536) ((60601523866 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0367.s0 RH1E6S16_0367.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0367.s0 RH1E6S16_0367.rest = RH1E6S16_0367.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0367.s0 :: RH1E6S16_0367.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0367.s0.t = ((60597129042 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0367.s0]
  have e1 : RH1E6S16_0367.sL.t = ((60601523866 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0367.sL]
  rw [e0, e1] at h
  exact h

theorem part_045_3 : RS5.BandZeros ((60592708238 : ℝ) / 65536) ((60601523866 : ℝ) / 65536) 254 := by
  have g0 := band_0366
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0367
  exact g1

end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((60592708238 : ℝ) / 65536) ((60601523866 : ℝ) / 65536) 254 := by
  apply RH1E6S16.part_045_3 <;> assumption
