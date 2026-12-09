-- Prove2me | solution 1 for RH1E6S15.part_079_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T12:51:30.42407+00:00
-- url     : https://prove2.me/submissions/e6fe339c-3de4-4e7f-89e1-930e58f409e4

import Definitions.hex_2f.hex_76.Def_RH1E6S15_D079_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S15

theorem band_0638 : RS5.BandZeros ((58523515149 : ℝ) / 65536) ((58527920698 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S15_0638.s0 RH1E6S15_0638.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S15_0638.s0 RH1E6S15_0638.rest = RH1E6S15_0638.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S15_0638.s0 :: RH1E6S15_0638.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S15_0638.s0.t = ((58523515149 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S15_0638.s0]
  have e1 : RH1E6S15_0638.sL.t = ((58527920698 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S15_0638.sL]
  rw [e0, e1] at h
  exact h

theorem band_0639 : RS5.BandZeros ((58527920698 : ℝ) / 65536) ((58532333701 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S15_0639.s0 RH1E6S15_0639.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S15_0639.s0 RH1E6S15_0639.rest = RH1E6S15_0639.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S15_0639.s0 :: RH1E6S15_0639.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S15_0639.s0.t = ((58527920698 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S15_0639.s0]
  have e1 : RH1E6S15_0639.sL.t = ((58532333701 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S15_0639.sL]
  rw [e0, e1] at h
  exact h

theorem part_079_3 : RS5.BandZeros ((58523515149 : ℝ) / 65536) ((58532333701 : ℝ) / 65536) 254 := by
  have g0 := band_0638
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0639
  exact g1

end RH1E6S15
open RH1E6S15 in
theorem solution : RS5.BandZeros ((58523515149 : ℝ) / 65536) ((58532333701 : ℝ) / 65536) 254 := by
  apply RH1E6S15.part_079_3 <;> assumption
