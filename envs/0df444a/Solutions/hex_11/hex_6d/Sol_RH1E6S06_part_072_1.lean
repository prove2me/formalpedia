-- Prove2me | solution 1 for RH1E6S06.part_072_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T21:57:19.835903+00:00
-- url     : https://prove2.me/submissions/51896410-1cff-46e0-b484-923266cb8144

import Definitions.hex_f1.hex_8a.Def_RH1E6S06_D072_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S06

theorem band_0578 : RS5.BandZeros ((28934712024 : ℝ) / 65536) ((28939407150 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S06_0578.s0 RH1E6S06_0578.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S06_0578.s0 RH1E6S06_0578.rest = RH1E6S06_0578.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S06_0578.s0 :: RH1E6S06_0578.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S06_0578.s0.t = ((28934712024 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0578.s0]
  have e1 : RH1E6S06_0578.sL.t = ((28939407150 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0578.sL]
  rw [e0, e1] at h
  exact h

theorem band_0579 : RS5.BandZeros ((28939407150 : ℝ) / 65536) ((28944087131 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S06_0579.s0 RH1E6S06_0579.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S06_0579.s0 RH1E6S06_0579.rest = RH1E6S06_0579.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S06_0579.s0 :: RH1E6S06_0579.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S06_0579.s0.t = ((28939407150 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0579.s0]
  have e1 : RH1E6S06_0579.sL.t = ((28944087131 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0579.sL]
  rw [e0, e1] at h
  exact h

theorem part_072_1 : RS5.BandZeros ((28934712024 : ℝ) / 65536) ((28944087131 : ℝ) / 65536) 254 := by
  have g0 := band_0578
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0579
  exact g1

end RH1E6S06
open RH1E6S06 in
theorem solution : RS5.BandZeros ((28934712024 : ℝ) / 65536) ((28944087131 : ℝ) / 65536) 254 := by
  apply RH1E6S06.part_072_1 <;> assumption
