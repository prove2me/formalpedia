-- Prove2me | solution 1 for RH1E6S09.part_008_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T08:33:58.3779+00:00
-- url     : https://prove2.me/submissions/25dec4e1-17cd-438b-8ee2-b27dc2d89111

import Definitions.hex_31.hex_ca.Def_RH1E6S09_D008_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S09

theorem band_0070 : RS5.BandZeros ((36366356848 : ℝ) / 65536) ((36370919151 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S09_0070.s0 RH1E6S09_0070.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S09_0070.s0 RH1E6S09_0070.rest = RH1E6S09_0070.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S09_0070.s0 :: RH1E6S09_0070.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S09_0070.s0.t = ((36366356848 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0070.s0]
  have e1 : RH1E6S09_0070.sL.t = ((36370919151 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0070.sL]
  rw [e0, e1] at h
  exact h

theorem band_0071 : RS5.BandZeros ((36370919151 : ℝ) / 65536) ((36375521899 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S09_0071.s0 RH1E6S09_0071.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S09_0071.s0 RH1E6S09_0071.rest = RH1E6S09_0071.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S09_0071.s0 :: RH1E6S09_0071.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S09_0071.s0.t = ((36370919151 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0071.s0]
  have e1 : RH1E6S09_0071.sL.t = ((36375521899 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0071.sL]
  rw [e0, e1] at h
  exact h

theorem part_008_3 : RS5.BandZeros ((36366356848 : ℝ) / 65536) ((36375521899 : ℝ) / 65536) 254 := by
  have g0 := band_0070
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0071
  exact g1

end RH1E6S09
open RH1E6S09 in
theorem solution : RS5.BandZeros ((36366356848 : ℝ) / 65536) ((36375521899 : ℝ) / 65536) 254 := by
  apply RH1E6S09.part_008_3 <;> assumption
