-- Prove2me | solution 1 for RH1E6S01.part_015_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-19T23:53:52.959728+00:00
-- url     : https://prove2.me/submissions/ce39c7ef-df0a-406c-868f-a56ee8b1075c

import Definitions.hex_21.hex_8a.Def_RH1E6S01_D015_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S01

theorem band_0126 : RS5.BandZeros ((10481956256 : ℝ) / 65536) ((10487121232 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S01_0126.s0 RH1E6S01_0126.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S01_0126.s0 RH1E6S01_0126.rest = RH1E6S01_0126.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S01_0126.s0 :: RH1E6S01_0126.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S01_0126.s0.t = ((10481956256 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0126.s0]
  have e1 : RH1E6S01_0126.sL.t = ((10487121232 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0126.sL]
  rw [e0, e1] at h
  exact h

theorem band_0127 : RS5.BandZeros ((10487121232 : ℝ) / 65536) ((10492265664 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S01_0127.s0 RH1E6S01_0127.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S01_0127.s0 RH1E6S01_0127.rest = RH1E6S01_0127.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S01_0127.s0 :: RH1E6S01_0127.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S01_0127.s0.t = ((10487121232 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0127.s0]
  have e1 : RH1E6S01_0127.sL.t = ((10492265664 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0127.sL]
  rw [e0, e1] at h
  exact h

theorem part_015_3 : RS5.BandZeros ((10481956256 : ℝ) / 65536) ((10492265664 : ℝ) / 65536) 254 := by
  have g0 := band_0126
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0127
  exact g1

end RH1E6S01
open RH1E6S01 in
theorem solution : RS5.BandZeros ((10481956256 : ℝ) / 65536) ((10492265664 : ℝ) / 65536) 254 := by
  apply RH1E6S01.part_015_3 <;> assumption
