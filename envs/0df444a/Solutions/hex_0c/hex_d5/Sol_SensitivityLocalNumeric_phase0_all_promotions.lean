-- Prove2me | solution 1 for SensitivityLocalNumeric.phase0_all_promotions
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-28T22:21:19.311822+00:00
-- url     : https://prove2.me/submissions/f716ec73-8a02-4e92-9b7e-fbe823c7b11c

import Definitions.hex_c9.hex_e6.Def_Sensitivity214439_Phase0_Solutions_LiteralProfileData
import Definitions.hex_41.hex_9f.Def_Sensitivity214439_Phase0_Solutions_LocalNumericCertificatesCore
import Definitions.hex_0a.hex_5e.Def_Sensitivity214439_Phase0_Solutions_LocalNumericData
import Definitions.hex_ae.hex_e6.Def_Sensitivity214439_Phase0_Solutions_LocalNumericRecurrence
import Mathlib.Tactic.IntervalCases
open SensitivityLocalNumeric
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem pc_5_6 : PromotionCertified phase0 input0 5 6 (p0 5 6) := by decide +kernel
theorem pc_5_7 : PromotionCertified phase0 input0 5 7 (p0 5 7) := by decide +kernel
theorem pc_5_8 : PromotionCertified phase0 input0 5 8 (p0 5 8) := by decide +kernel
theorem pc_5_9 : PromotionCertified phase0 input0 5 9 (p0 5 9) := by decide +kernel
theorem pc_5_10 : PromotionCertified phase0 input0 5 10 (p0 5 10) := by decide +kernel
theorem pc_5_11 : PromotionCertified phase0 input0 5 11 (p0 5 11) := by decide +kernel
theorem pc_6_7 : PromotionCertified phase0 input0 6 7 (p0 6 7) := by decide +kernel
theorem pc_6_8 : PromotionCertified phase0 input0 6 8 (p0 6 8) := by decide +kernel
theorem pc_6_9 : PromotionCertified phase0 input0 6 9 (p0 6 9) := by decide +kernel
theorem pc_6_10 : PromotionCertified phase0 input0 6 10 (p0 6 10) := by decide +kernel
theorem pc_6_11 : PromotionCertified phase0 input0 6 11 (p0 6 11) := by decide +kernel
theorem pc_7_8 : PromotionCertified phase0 input0 7 8 (p0 7 8) := by decide +kernel
theorem pc_7_9 : PromotionCertified phase0 input0 7 9 (p0 7 9) := by decide +kernel
theorem pc_7_10 : PromotionCertified phase0 input0 7 10 (p0 7 10) := by decide +kernel
theorem pc_7_11 : PromotionCertified phase0 input0 7 11 (p0 7 11) := by decide +kernel
theorem pc_8_9 : PromotionCertified phase0 input0 8 9 (p0 8 9) := by decide +kernel
theorem pc_8_10 : PromotionCertified phase0 input0 8 10 (p0 8 10) := by decide +kernel
theorem pc_8_11 : PromotionCertified phase0 input0 8 11 (p0 8 11) := by decide +kernel
theorem pc_9_10 : PromotionCertified phase0 input0 9 10 (p0 9 10) := by decide +kernel
theorem pc_9_11 : PromotionCertified phase0 input0 9 11 (p0 9 11) := by decide +kernel
theorem pc_10_11 : PromotionCertified phase0 input0 10 11 (p0 10 11) := by decide +kernel

theorem solution : ∀ x n : Fin 12, 5 ≤ x.val → x < n →
    PromotionCertified phase0 input0 x n (p0 x.val n.val) := by
  rintro ⟨x, hx⟩ ⟨n, hn⟩ h5 hxn
  simp only [Fin.mk_lt_mk] at hxn h5
  interval_cases x <;> (try omega) <;> interval_cases n <;> (try omega)
  · exact pc_5_6
  · exact pc_5_7
  · exact pc_5_8
  · exact pc_5_9
  · exact pc_5_10
  · exact pc_5_11
  · exact pc_6_7
  · exact pc_6_8
  · exact pc_6_9
  · exact pc_6_10
  · exact pc_6_11
  · exact pc_7_8
  · exact pc_7_9
  · exact pc_7_10
  · exact pc_7_11
  · exact pc_8_9
  · exact pc_8_10
  · exact pc_8_11
  · exact pc_9_10
  · exact pc_9_11
  · exact pc_10_11
