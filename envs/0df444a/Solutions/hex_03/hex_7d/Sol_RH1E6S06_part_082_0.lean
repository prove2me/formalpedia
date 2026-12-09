-- Prove2me | solution 1 for RH1E6S06.part_082_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T22:34:53.229828+00:00
-- url     : https://prove2.me/submissions/4d63389f-b933-444b-b033-f829c7dd4031

import Definitions.hex_f1.hex_06.Def_RH1E6S06_D082_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S06

theorem band_0656 : RS5.BandZeros ((29300027719 : ℝ) / 65536) ((29304694556 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S06_0656.s0 RH1E6S06_0656.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S06_0656.s0 RH1E6S06_0656.rest = RH1E6S06_0656.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S06_0656.s0 :: RH1E6S06_0656.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S06_0656.s0.t = ((29300027719 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0656.s0]
  have e1 : RH1E6S06_0656.sL.t = ((29304694556 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0656.sL]
  rw [e0, e1] at h
  exact h

theorem band_0657 : RS5.BandZeros ((29304694556 : ℝ) / 65536) ((29309365322 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S06_0657.s0 RH1E6S06_0657.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S06_0657.s0 RH1E6S06_0657.rest = RH1E6S06_0657.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S06_0657.s0 :: RH1E6S06_0657.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S06_0657.s0.t = ((29304694556 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0657.s0]
  have e1 : RH1E6S06_0657.sL.t = ((29309365322 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0657.sL]
  rw [e0, e1] at h
  exact h

theorem part_082_0 : RS5.BandZeros ((29300027719 : ℝ) / 65536) ((29309365322 : ℝ) / 65536) 254 := by
  have g0 := band_0656
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0657
  exact g1

end RH1E6S06
open RH1E6S06 in
theorem solution : RS5.BandZeros ((29300027719 : ℝ) / 65536) ((29309365322 : ℝ) / 65536) 254 := by
  apply RH1E6S06.part_082_0 <;> assumption
