-- Prove2me | solution 1 for RH1E6S03.part_044_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T06:52:32.875053+00:00
-- url     : https://prove2.me/submissions/47be6739-5dbb-4dd0-b2b8-bcb37a9629b0

import Definitions.hex_02.hex_9d.Def_RH1E6S03_D044_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S03

theorem band_0352 : RS5.BandZeros ((18113704013 : ℝ) / 65536) ((18118585537 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S03_0352.s0 RH1E6S03_0352.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S03_0352.s0 RH1E6S03_0352.rest = RH1E6S03_0352.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S03_0352.s0 :: RH1E6S03_0352.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S03_0352.s0.t = ((18113704013 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0352.s0]
  have e1 : RH1E6S03_0352.sL.t = ((18118585537 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0352.sL]
  rw [e0, e1] at h
  exact h

theorem band_0353 : RS5.BandZeros ((18118585537 : ℝ) / 65536) ((18123466938 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S03_0353.s0 RH1E6S03_0353.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S03_0353.s0 RH1E6S03_0353.rest = RH1E6S03_0353.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S03_0353.s0 :: RH1E6S03_0353.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S03_0353.s0.t = ((18118585537 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0353.s0]
  have e1 : RH1E6S03_0353.sL.t = ((18123466938 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0353.sL]
  rw [e0, e1] at h
  exact h

theorem part_044_0 : RS5.BandZeros ((18113704013 : ℝ) / 65536) ((18123466938 : ℝ) / 65536) 254 := by
  have g0 := band_0352
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0353
  exact g1

end RH1E6S03
open RH1E6S03 in
theorem solution : RS5.BandZeros ((18113704013 : ℝ) / 65536) ((18123466938 : ℝ) / 65536) 254 := by
  apply RH1E6S03.part_044_0 <;> assumption
