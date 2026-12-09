-- Prove2me | solution 1 for RH1E6S06.part_083_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T22:37:40.437954+00:00
-- url     : https://prove2.me/submissions/3ea1462c-f1b2-4337-b799-79de5bd7edcb

import Definitions.hex_6f.hex_b3.Def_RH1E6S06_D083_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S06

theorem band_0664 : RS5.BandZeros ((29337467061 : ℝ) / 65536) ((29342136124 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S06_0664.s0 RH1E6S06_0664.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S06_0664.s0 RH1E6S06_0664.rest = RH1E6S06_0664.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S06_0664.s0 :: RH1E6S06_0664.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S06_0664.s0.t = ((29337467061 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0664.s0]
  have e1 : RH1E6S06_0664.sL.t = ((29342136124 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0664.sL]
  rw [e0, e1] at h
  exact h

theorem band_0665 : RS5.BandZeros ((29342136124 : ℝ) / 65536) ((29346819212 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S06_0665.s0 RH1E6S06_0665.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S06_0665.s0 RH1E6S06_0665.rest = RH1E6S06_0665.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S06_0665.s0 :: RH1E6S06_0665.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S06_0665.s0.t = ((29342136124 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0665.s0]
  have e1 : RH1E6S06_0665.sL.t = ((29346819212 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0665.sL]
  rw [e0, e1] at h
  exact h

theorem part_083_0 : RS5.BandZeros ((29337467061 : ℝ) / 65536) ((29346819212 : ℝ) / 65536) 254 := by
  have g0 := band_0664
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0665
  exact g1

end RH1E6S06
open RH1E6S06 in
theorem solution : RS5.BandZeros ((29337467061 : ℝ) / 65536) ((29346819212 : ℝ) / 65536) 254 := by
  apply RH1E6S06.part_083_0 <;> assumption
