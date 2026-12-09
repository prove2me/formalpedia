-- Prove2me | solution 1 for RH1E6S01.part_067_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T01:39:33.139112+00:00
-- url     : https://prove2.me/submissions/fd65c968-85b0-4d1e-b998-8f5f859fd923

import Definitions.hex_c8.hex_1a.Def_RH1E6S01_D067_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S01

theorem band_0538 : RS5.BandZeros ((12586234645 : ℝ) / 65536) ((12591318118 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S01_0538.s0 RH1E6S01_0538.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S01_0538.s0 RH1E6S01_0538.rest = RH1E6S01_0538.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S01_0538.s0 :: RH1E6S01_0538.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S01_0538.s0.t = ((12586234645 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0538.s0]
  have e1 : RH1E6S01_0538.sL.t = ((12591318118 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0538.sL]
  rw [e0, e1] at h
  exact h

theorem band_0539 : RS5.BandZeros ((12591318118 : ℝ) / 65536) ((12596371491 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S01_0539.s0 RH1E6S01_0539.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S01_0539.s0 RH1E6S01_0539.rest = RH1E6S01_0539.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S01_0539.s0 :: RH1E6S01_0539.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S01_0539.s0.t = ((12591318118 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0539.s0]
  have e1 : RH1E6S01_0539.sL.t = ((12596371491 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0539.sL]
  rw [e0, e1] at h
  exact h

theorem part_067_1 : RS5.BandZeros ((12586234645 : ℝ) / 65536) ((12596371491 : ℝ) / 65536) 254 := by
  have g0 := band_0538
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0539
  exact g1

end RH1E6S01
open RH1E6S01 in
theorem solution : RS5.BandZeros ((12586234645 : ℝ) / 65536) ((12596371491 : ℝ) / 65536) 254 := by
  apply RH1E6S01.part_067_1 <;> assumption
