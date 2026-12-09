-- Prove2me | solution 1 for RH1E6S12.part_082_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T17:19:04.944094+00:00
-- url     : https://prove2.me/submissions/6351da23-4d56-4ac8-b9eb-0ce72c8e0547

import Definitions.hex_90.hex_19.Def_RH1E6S12_D082_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S12

theorem band_0662 : RS5.BandZeros ((48846176060 : ℝ) / 65536) ((48850658818 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S12_0662.s0 RH1E6S12_0662.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S12_0662.s0 RH1E6S12_0662.rest = RH1E6S12_0662.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S12_0662.s0 :: RH1E6S12_0662.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S12_0662.s0.t = ((48846176060 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0662.s0]
  have e1 : RH1E6S12_0662.sL.t = ((48850658818 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0662.sL]
  rw [e0, e1] at h
  exact h

theorem band_0663 : RS5.BandZeros ((48850658818 : ℝ) / 65536) ((48855131180 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S12_0663.s0 RH1E6S12_0663.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S12_0663.s0 RH1E6S12_0663.rest = RH1E6S12_0663.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S12_0663.s0 :: RH1E6S12_0663.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S12_0663.s0.t = ((48850658818 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0663.s0]
  have e1 : RH1E6S12_0663.sL.t = ((48855131180 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0663.sL]
  rw [e0, e1] at h
  exact h

theorem part_082_3 : RS5.BandZeros ((48846176060 : ℝ) / 65536) ((48855131180 : ℝ) / 65536) 254 := by
  have g0 := band_0662
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0663
  exact g1

end RH1E6S12
open RH1E6S12 in
theorem solution : RS5.BandZeros ((48846176060 : ℝ) / 65536) ((48855131180 : ℝ) / 65536) 254 := by
  apply RH1E6S12.part_082_3 <;> assumption
