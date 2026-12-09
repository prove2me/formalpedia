-- Prove2me | solution 1 for RH1E6S05.part_053_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T14:36:58.779608+00:00
-- url     : https://prove2.me/submissions/10132d1f-a01a-4bf5-acb1-12478ae3e72c

import Definitions.hex_07.hex_bf.Def_RH1E6S05_D053_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S05

theorem band_0428 : RS5.BandZeros ((24977752148 : ℝ) / 65536) ((24982500614 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S05_0428.s0 RH1E6S05_0428.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S05_0428.s0 RH1E6S05_0428.rest = RH1E6S05_0428.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S05_0428.s0 :: RH1E6S05_0428.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S05_0428.s0.t = ((24977752148 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0428.s0]
  have e1 : RH1E6S05_0428.sL.t = ((24982500614 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0428.sL]
  rw [e0, e1] at h
  exact h

theorem band_0429 : RS5.BandZeros ((24982500614 : ℝ) / 65536) ((24987239651 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S05_0429.s0 RH1E6S05_0429.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S05_0429.s0 RH1E6S05_0429.rest = RH1E6S05_0429.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S05_0429.s0 :: RH1E6S05_0429.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S05_0429.s0.t = ((24982500614 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0429.s0]
  have e1 : RH1E6S05_0429.sL.t = ((24987239651 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0429.sL]
  rw [e0, e1] at h
  exact h

theorem part_053_2 : RS5.BandZeros ((24977752148 : ℝ) / 65536) ((24987239651 : ℝ) / 65536) 254 := by
  have g0 := band_0428
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0429
  exact g1

end RH1E6S05
open RH1E6S05 in
theorem solution : RS5.BandZeros ((24977752148 : ℝ) / 65536) ((24987239651 : ℝ) / 65536) 254 := by
  apply RH1E6S05.part_053_2 <;> assumption
