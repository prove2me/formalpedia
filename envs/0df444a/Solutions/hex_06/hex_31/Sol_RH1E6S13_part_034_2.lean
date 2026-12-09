-- Prove2me | solution 1 for RH1E6S13.part_034_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T22:33:59.181783+00:00
-- url     : https://prove2.me/submissions/def6fd16-bc63-49c5-bb67-5ccac34d7bc0

import Definitions.hex_fc.hex_dd.Def_RH1E6S13_D034_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem band_0276 : RS5.BandZeros ((50385388648 : ℝ) / 65536) ((50389843914 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S13_0276.s0 RH1E6S13_0276.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S13_0276.s0 RH1E6S13_0276.rest = RH1E6S13_0276.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S13_0276.s0 :: RH1E6S13_0276.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S13_0276.s0.t = ((50385388648 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0276.s0]
  have e1 : RH1E6S13_0276.sL.t = ((50389843914 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0276.sL]
  rw [e0, e1] at h
  exact h

theorem band_0277 : RS5.BandZeros ((50389843914 : ℝ) / 65536) ((50394307934 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S13_0277.s0 RH1E6S13_0277.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S13_0277.s0 RH1E6S13_0277.rest = RH1E6S13_0277.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S13_0277.s0 :: RH1E6S13_0277.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S13_0277.s0.t = ((50389843914 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0277.s0]
  have e1 : RH1E6S13_0277.sL.t = ((50394307934 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0277.sL]
  rw [e0, e1] at h
  exact h

theorem part_034_2 : RS5.BandZeros ((50385388648 : ℝ) / 65536) ((50394307934 : ℝ) / 65536) 254 := by
  have g0 := band_0276
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0277
  exact g1

end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((50385388648 : ℝ) / 65536) ((50394307934 : ℝ) / 65536) 254 := by
  apply RH1E6S13.part_034_2 <;> assumption
