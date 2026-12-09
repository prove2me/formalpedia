-- Prove2me | solution 1 for RH1E6S08.part_010_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T04:25:51.0257+00:00
-- url     : https://prove2.me/submissions/9dde5279-c904-4b81-b117-eda16db93ef5

import Definitions.hex_6d.hex_3a.Def_RH1E6S08_D010_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S08

theorem band_0084 : RS5.BandZeros ((33157085299 : ℝ) / 65536) ((33161733328 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0084.s0 RH1E6S08_0084.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0084.s0 RH1E6S08_0084.rest = RH1E6S08_0084.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0084.s0 :: RH1E6S08_0084.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0084.s0.t = ((33157085299 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0084.s0]
  have e1 : RH1E6S08_0084.sL.t = ((33161733328 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0084.sL]
  rw [e0, e1] at h
  exact h

theorem band_0085 : RS5.BandZeros ((33161733328 : ℝ) / 65536) ((33166360802 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0085.s0 RH1E6S08_0085.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0085.s0 RH1E6S08_0085.rest = RH1E6S08_0085.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0085.s0 :: RH1E6S08_0085.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0085.s0.t = ((33161733328 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0085.s0]
  have e1 : RH1E6S08_0085.sL.t = ((33166360802 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0085.sL]
  rw [e0, e1] at h
  exact h

theorem part_010_2 : RS5.BandZeros ((33157085299 : ℝ) / 65536) ((33166360802 : ℝ) / 65536) 254 := by
  have g0 := band_0084
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0085
  exact g1

end RH1E6S08
open RH1E6S08 in
theorem solution : RS5.BandZeros ((33157085299 : ℝ) / 65536) ((33166360802 : ℝ) / 65536) 254 := by
  apply RH1E6S08.part_010_2 <;> assumption
