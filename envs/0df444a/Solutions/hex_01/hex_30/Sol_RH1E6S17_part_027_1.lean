-- Prove2me | solution 1 for RH1E6S17.part_027_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T21:02:45.091803+00:00
-- url     : https://prove2.me/submissions/f59a37e4-6fc1-4519-8579-8c70e23909b8

import Definitions.hex_28.hex_e4.Def_RH1E6S17_D027_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S17

theorem band_0218 : RS5.BandZeros ((63214485099 : ℝ) / 65536) ((63218881602 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S17_0218.s0 RH1E6S17_0218.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S17_0218.s0 RH1E6S17_0218.rest = RH1E6S17_0218.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S17_0218.s0 :: RH1E6S17_0218.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S17_0218.s0.t = ((63214485099 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0218.s0]
  have e1 : RH1E6S17_0218.sL.t = ((63218881602 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0218.sL]
  rw [e0, e1] at h
  exact h

theorem band_0219 : RS5.BandZeros ((63218881602 : ℝ) / 65536) ((63223252218 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S17_0219.s0 RH1E6S17_0219.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S17_0219.s0 RH1E6S17_0219.rest = RH1E6S17_0219.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S17_0219.s0 :: RH1E6S17_0219.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S17_0219.s0.t = ((63218881602 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0219.s0]
  have e1 : RH1E6S17_0219.sL.t = ((63223252218 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0219.sL]
  rw [e0, e1] at h
  exact h

theorem part_027_1 : RS5.BandZeros ((63214485099 : ℝ) / 65536) ((63223252218 : ℝ) / 65536) 254 := by
  have g0 := band_0218
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0219
  exact g1

end RH1E6S17
open RH1E6S17 in
theorem solution : RS5.BandZeros ((63214485099 : ℝ) / 65536) ((63223252218 : ℝ) / 65536) 254 := by
  apply RH1E6S17.part_027_1 <;> assumption
