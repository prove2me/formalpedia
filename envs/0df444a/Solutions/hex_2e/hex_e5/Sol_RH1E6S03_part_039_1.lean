-- Prove2me | solution 1 for RH1E6S03.part_039_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T06:40:20.009366+00:00
-- url     : https://prove2.me/submissions/88fb6377-06dd-4d3f-b6da-7bd3e1af0268

import Definitions.hex_55.hex_aa.Def_RH1E6S03_D039_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S03

theorem band_0314 : RS5.BandZeros ((17927738667 : ℝ) / 65536) ((17932634544 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S03_0314.s0 RH1E6S03_0314.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S03_0314.s0 RH1E6S03_0314.rest = RH1E6S03_0314.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S03_0314.s0 :: RH1E6S03_0314.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S03_0314.s0.t = ((17927738667 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0314.s0]
  have e1 : RH1E6S03_0314.sL.t = ((17932634544 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0314.sL]
  rw [e0, e1] at h
  exact h

theorem band_0315 : RS5.BandZeros ((17932634544 : ℝ) / 65536) ((17937520659 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S03_0315.s0 RH1E6S03_0315.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S03_0315.s0 RH1E6S03_0315.rest = RH1E6S03_0315.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S03_0315.s0 :: RH1E6S03_0315.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S03_0315.s0.t = ((17932634544 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0315.s0]
  have e1 : RH1E6S03_0315.sL.t = ((17937520659 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0315.sL]
  rw [e0, e1] at h
  exact h

theorem part_039_1 : RS5.BandZeros ((17927738667 : ℝ) / 65536) ((17937520659 : ℝ) / 65536) 254 := by
  have g0 := band_0314
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0315
  exact g1

end RH1E6S03
open RH1E6S03 in
theorem solution : RS5.BandZeros ((17927738667 : ℝ) / 65536) ((17937520659 : ℝ) / 65536) 254 := by
  apply RH1E6S03.part_039_1 <;> assumption
