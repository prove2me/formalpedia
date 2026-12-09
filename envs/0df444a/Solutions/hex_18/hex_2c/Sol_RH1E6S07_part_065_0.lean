-- Prove2me | solution 1 for RH1E6S07.part_065_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T01:58:06.311711+00:00
-- url     : https://prove2.me/submissions/1efcb503-9503-4260-9fc0-cac64dc741ca

import Definitions.hex_18.hex_86.Def_RH1E6S07_D065_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S07

theorem band_0520 : RS5.BandZeros ((31915075102 : ℝ) / 65536) ((31919698394 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S07_0520.s0 RH1E6S07_0520.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S07_0520.s0 RH1E6S07_0520.rest = RH1E6S07_0520.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S07_0520.s0 :: RH1E6S07_0520.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S07_0520.s0.t = ((31915075102 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0520.s0]
  have e1 : RH1E6S07_0520.sL.t = ((31919698394 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0520.sL]
  rw [e0, e1] at h
  exact h

theorem band_0521 : RS5.BandZeros ((31919698394 : ℝ) / 65536) ((31924331343 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S07_0521.s0 RH1E6S07_0521.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S07_0521.s0 RH1E6S07_0521.rest = RH1E6S07_0521.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S07_0521.s0 :: RH1E6S07_0521.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S07_0521.s0.t = ((31919698394 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0521.s0]
  have e1 : RH1E6S07_0521.sL.t = ((31924331343 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0521.sL]
  rw [e0, e1] at h
  exact h

theorem part_065_0 : RS5.BandZeros ((31915075102 : ℝ) / 65536) ((31924331343 : ℝ) / 65536) 254 := by
  have g0 := band_0520
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0521
  exact g1

end RH1E6S07
open RH1E6S07 in
theorem solution : RS5.BandZeros ((31915075102 : ℝ) / 65536) ((31924331343 : ℝ) / 65536) 254 := by
  apply RH1E6S07.part_065_0 <;> assumption
