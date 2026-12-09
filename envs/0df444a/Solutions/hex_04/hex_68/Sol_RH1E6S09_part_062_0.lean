-- Prove2me | solution 1 for RH1E6S09.part_062_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T13:26:27.247481+00:00
-- url     : https://prove2.me/submissions/df3243e1-cfa0-4881-bd7c-bc3e09a942ae

import Definitions.hex_77.hex_cc.Def_RH1E6S09_D062_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S09

theorem band_0496 : RS5.BandZeros ((38317960712 : ℝ) / 65536) ((38322535064 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S09_0496.s0 RH1E6S09_0496.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S09_0496.s0 RH1E6S09_0496.rest = RH1E6S09_0496.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S09_0496.s0 :: RH1E6S09_0496.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S09_0496.s0.t = ((38317960712 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0496.s0]
  have e1 : RH1E6S09_0496.sL.t = ((38322535064 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0496.sL]
  rw [e0, e1] at h
  exact h

theorem band_0497 : RS5.BandZeros ((38322535064 : ℝ) / 65536) ((38327092758 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S09_0497.s0 RH1E6S09_0497.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S09_0497.s0 RH1E6S09_0497.rest = RH1E6S09_0497.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S09_0497.s0 :: RH1E6S09_0497.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S09_0497.s0.t = ((38322535064 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0497.s0]
  have e1 : RH1E6S09_0497.sL.t = ((38327092758 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0497.sL]
  rw [e0, e1] at h
  exact h

theorem part_062_0 : RS5.BandZeros ((38317960712 : ℝ) / 65536) ((38327092758 : ℝ) / 65536) 254 := by
  have g0 := band_0496
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0497
  exact g1

end RH1E6S09
open RH1E6S09 in
theorem solution : RS5.BandZeros ((38317960712 : ℝ) / 65536) ((38327092758 : ℝ) / 65536) 254 := by
  apply RH1E6S09.part_062_0 <;> assumption
