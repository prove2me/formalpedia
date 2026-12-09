-- Prove2me | solution 1 for RH1E6S12.part_010_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T07:53:59.325226+00:00
-- url     : https://prove2.me/submissions/423e01af-f982-41c5-9271-3916c9d61f88

import Definitions.hex_09.hex_ed.Def_RH1E6S12_D010_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S12

theorem band_0080 : RS5.BandZeros ((46235099373 : ℝ) / 65536) ((46239591818 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S12_0080.s0 RH1E6S12_0080.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S12_0080.s0 RH1E6S12_0080.rest = RH1E6S12_0080.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S12_0080.s0 :: RH1E6S12_0080.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S12_0080.s0.t = ((46235099373 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0080.s0]
  have e1 : RH1E6S12_0080.sL.t = ((46239591818 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0080.sL]
  rw [e0, e1] at h
  exact h

theorem band_0081 : RS5.BandZeros ((46239591818 : ℝ) / 65536) ((46244097684 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S12_0081.s0 RH1E6S12_0081.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S12_0081.s0 RH1E6S12_0081.rest = RH1E6S12_0081.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S12_0081.s0 :: RH1E6S12_0081.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S12_0081.s0.t = ((46239591818 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0081.s0]
  have e1 : RH1E6S12_0081.sL.t = ((46244097684 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0081.sL]
  rw [e0, e1] at h
  exact h

theorem part_010_0 : RS5.BandZeros ((46235099373 : ℝ) / 65536) ((46244097684 : ℝ) / 65536) 254 := by
  have g0 := band_0080
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0081
  exact g1

end RH1E6S12
open RH1E6S12 in
theorem solution : RS5.BandZeros ((46235099373 : ℝ) / 65536) ((46244097684 : ℝ) / 65536) 254 := by
  apply RH1E6S12.part_010_0 <;> assumption
