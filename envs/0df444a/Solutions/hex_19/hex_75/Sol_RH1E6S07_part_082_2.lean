-- Prove2me | solution 1 for RH1E6S07.part_082_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T03:42:39.535494+00:00
-- url     : https://prove2.me/submissions/cdee0d51-0512-4d90-b936-eec8b4fb09cf

import Definitions.hex_0e.hex_30.Def_RH1E6S07_D082_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S07

theorem band_0660 : RS5.BandZeros ((32564780704 : ℝ) / 65536) ((32569425736 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S07_0660.s0 RH1E6S07_0660.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S07_0660.s0 RH1E6S07_0660.rest = RH1E6S07_0660.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S07_0660.s0 :: RH1E6S07_0660.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S07_0660.s0.t = ((32564780704 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0660.s0]
  have e1 : RH1E6S07_0660.sL.t = ((32569425736 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0660.sL]
  rw [e0, e1] at h
  exact h

theorem band_0661 : RS5.BandZeros ((32569425736 : ℝ) / 65536) ((32574074304 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S07_0661.s0 RH1E6S07_0661.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S07_0661.s0 RH1E6S07_0661.rest = RH1E6S07_0661.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S07_0661.s0 :: RH1E6S07_0661.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S07_0661.s0.t = ((32569425736 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0661.s0]
  have e1 : RH1E6S07_0661.sL.t = ((32574074304 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0661.sL]
  rw [e0, e1] at h
  exact h

theorem part_082_2 : RS5.BandZeros ((32564780704 : ℝ) / 65536) ((32574074304 : ℝ) / 65536) 254 := by
  have g0 := band_0660
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0661
  exact g1

end RH1E6S07
open RH1E6S07 in
theorem solution : RS5.BandZeros ((32564780704 : ℝ) / 65536) ((32574074304 : ℝ) / 65536) 254 := by
  apply RH1E6S07.part_082_2 <;> assumption
