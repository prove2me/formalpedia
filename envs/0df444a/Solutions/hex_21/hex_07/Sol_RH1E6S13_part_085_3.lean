-- Prove2me | solution 1 for RH1E6S13.part_085_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T02:01:52.611833+00:00
-- url     : https://prove2.me/submissions/818fb757-b3b5-4819-b441-be50c168ebe6

import Definitions.hex_88.hex_25.Def_RH1E6S13_D085_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem band_0686 : RS5.BandZeros ((52212853384 : ℝ) / 65536) ((52217321425 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S13_0686.s0 RH1E6S13_0686.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S13_0686.s0 RH1E6S13_0686.rest = RH1E6S13_0686.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S13_0686.s0 :: RH1E6S13_0686.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S13_0686.s0.t = ((52212853384 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0686.s0]
  have e1 : RH1E6S13_0686.sL.t = ((52217321425 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0686.sL]
  rw [e0, e1] at h
  exact h

theorem band_0687 : RS5.BandZeros ((52217321425 : ℝ) / 65536) ((52221754390 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S13_0687.s0 RH1E6S13_0687.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S13_0687.s0 RH1E6S13_0687.rest = RH1E6S13_0687.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S13_0687.s0 :: RH1E6S13_0687.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S13_0687.s0.t = ((52217321425 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0687.s0]
  have e1 : RH1E6S13_0687.sL.t = ((52221754390 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0687.sL]
  rw [e0, e1] at h
  exact h

theorem part_085_3 : RS5.BandZeros ((52212853384 : ℝ) / 65536) ((52221754390 : ℝ) / 65536) 254 := by
  have g0 := band_0686
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0687
  exact g1

end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((52212853384 : ℝ) / 65536) ((52221754390 : ℝ) / 65536) 254 := by
  apply RH1E6S13.part_085_3 <;> assumption
