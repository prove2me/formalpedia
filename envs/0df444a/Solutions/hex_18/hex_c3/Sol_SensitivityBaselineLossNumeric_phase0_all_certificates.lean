-- Prove2me | solution 1 for SensitivityBaselineLossNumeric.phase0_all_certificates
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-28T22:25:41.912967+00:00
-- url     : https://prove2.me/submissions/e4ca6cf5-c17b-4e4b-8483-64a6bc7bdd52

import Definitions.hex_ac.hex_13.Def_Sensitivity214439_Phase0_Solutions_BaselineLossData
import Definitions.hex_96.hex_bd.Def_Sensitivity214439_Phase0_Solutions_BaselineLossNumeric
import Definitions.hex_34.hex_3e.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M00_07
import Definitions.hex_51.hex_00.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M00_08
import Definitions.hex_0f.hex_ba.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M00_09
import Definitions.hex_5f.hex_5b.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M02_09
import Definitions.hex_52.hex_33.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M05_09
import Definitions.hex_c5.hex_14.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M08_09
import Definitions.hex_0d.hex_34.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M00_10
import Definitions.hex_aa.hex_e4.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M01_10
import Definitions.hex_ec.hex_27.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M02_10
import Definitions.hex_b4.hex_d4.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M03_10
import Definitions.hex_d3.hex_48.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M04_10
import Definitions.hex_2b.hex_8b.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M05_10
import Definitions.hex_9d.hex_d1.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M06_10
import Definitions.hex_7b.hex_f2.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M07_10
import Definitions.hex_91.hex_fa.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M08_10
import Definitions.hex_db.hex_1f.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M09_10
import Definitions.hex_32.hex_2f.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M10_10
import Definitions.hex_f6.hex_69.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M00_11
import Definitions.hex_83.hex_fa.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M01_11
import Definitions.hex_3a.hex_a6.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M02_11
import Definitions.hex_16.hex_89.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M03_11
import Definitions.hex_ff.hex_79.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M04_11
import Definitions.hex_c5.hex_8f.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M05_11
import Definitions.hex_df.hex_3b.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M06_11
import Definitions.hex_b2.hex_4b.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M07_11
import Definitions.hex_20.hex_e8.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M08_11
import Definitions.hex_db.hex_9e.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M09_11
import Definitions.hex_38.hex_ff.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M10_11
import Definitions.hex_59.hex_f7.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M11_11
import Mathlib.Tactic.IntervalCases
import Theorems.hex_b6.hex_d1.Thm_SensitivityBaselineLossNumeric_phase0_mcert_0_0
import Theorems.hex_d2.hex_41.Thm_SensitivityBaselineLossNumeric_phase0_mcert_0_1
import Theorems.hex_a0.hex_d9.Thm_SensitivityBaselineLossNumeric_phase0_mcert_0_2
import Theorems.hex_93.hex_ba.Thm_SensitivityBaselineLossNumeric_phase0_mcert_0_3
import Theorems.hex_5d.hex_c3.Thm_SensitivityBaselineLossNumeric_phase0_mcert_0_4
import Theorems.hex_2c.hex_1e.Thm_SensitivityBaselineLossNumeric_phase0_mcert_0_5
import Theorems.hex_7f.hex_40.Thm_SensitivityBaselineLossNumeric_phase0_mcert_0_6
import Theorems.hex_1e.hex_e1.Thm_SensitivityBaselineLossNumeric_phase0_mcert_1_1
import Theorems.hex_7e.hex_48.Thm_SensitivityBaselineLossNumeric_phase0_mcert_1_2
import Theorems.hex_ea.hex_35.Thm_SensitivityBaselineLossNumeric_phase0_mcert_1_3
import Theorems.hex_c6.hex_5b.Thm_SensitivityBaselineLossNumeric_phase0_mcert_1_4
import Theorems.hex_f7.hex_1e.Thm_SensitivityBaselineLossNumeric_phase0_mcert_1_5
import Theorems.hex_6b.hex_e1.Thm_SensitivityBaselineLossNumeric_phase0_mcert_1_6
import Theorems.hex_ad.hex_66.Thm_SensitivityBaselineLossNumeric_phase0_mcert_1_7
import Theorems.hex_10.hex_20.Thm_SensitivityBaselineLossNumeric_phase0_mcert_1_8
import Theorems.hex_1c.hex_45.Thm_SensitivityBaselineLossNumeric_phase0_mcert_1_9
import Theorems.hex_87.hex_0a.Thm_SensitivityBaselineLossNumeric_phase0_mcert_2_2
import Theorems.hex_0b.hex_69.Thm_SensitivityBaselineLossNumeric_phase0_mcert_2_3
import Theorems.hex_06.hex_40.Thm_SensitivityBaselineLossNumeric_phase0_mcert_2_4
import Theorems.hex_51.hex_ef.Thm_SensitivityBaselineLossNumeric_phase0_mcert_2_5
import Theorems.hex_e4.hex_ae.Thm_SensitivityBaselineLossNumeric_phase0_mcert_2_6
import Theorems.hex_eb.hex_c4.Thm_SensitivityBaselineLossNumeric_phase0_mcert_2_7
import Theorems.hex_2c.hex_ef.Thm_SensitivityBaselineLossNumeric_phase0_mcert_2_8
import Theorems.hex_53.hex_3d.Thm_SensitivityBaselineLossNumeric_phase0_mcert_3_3
import Theorems.hex_96.hex_9e.Thm_SensitivityBaselineLossNumeric_phase0_mcert_3_4
import Theorems.hex_da.hex_8f.Thm_SensitivityBaselineLossNumeric_phase0_mcert_3_5
import Theorems.hex_93.hex_5c.Thm_SensitivityBaselineLossNumeric_phase0_mcert_3_6
import Theorems.hex_64.hex_2b.Thm_SensitivityBaselineLossNumeric_phase0_mcert_3_7
import Theorems.hex_e6.hex_62.Thm_SensitivityBaselineLossNumeric_phase0_mcert_3_8
import Theorems.hex_3c.hex_f2.Thm_SensitivityBaselineLossNumeric_phase0_mcert_3_9
import Theorems.hex_8a.hex_51.Thm_SensitivityBaselineLossNumeric_phase0_mcert_4_4
import Theorems.hex_3c.hex_5f.Thm_SensitivityBaselineLossNumeric_phase0_mcert_4_5
import Theorems.hex_46.hex_b2.Thm_SensitivityBaselineLossNumeric_phase0_mcert_4_6
import Theorems.hex_d3.hex_cd.Thm_SensitivityBaselineLossNumeric_phase0_mcert_4_7
import Theorems.hex_89.hex_da.Thm_SensitivityBaselineLossNumeric_phase0_mcert_4_8
import Theorems.hex_d1.hex_e0.Thm_SensitivityBaselineLossNumeric_phase0_mcert_4_9
import Theorems.hex_6a.hex_1e.Thm_SensitivityBaselineLossNumeric_phase0_mcert_5_5
import Theorems.hex_93.hex_b3.Thm_SensitivityBaselineLossNumeric_phase0_mcert_5_6
import Theorems.hex_0a.hex_22.Thm_SensitivityBaselineLossNumeric_phase0_mcert_5_7
import Theorems.hex_66.hex_34.Thm_SensitivityBaselineLossNumeric_phase0_mcert_5_8
import Theorems.hex_e6.hex_c5.Thm_SensitivityBaselineLossNumeric_phase0_mcert_6_6
import Theorems.hex_0e.hex_be.Thm_SensitivityBaselineLossNumeric_phase0_mcert_6_7
import Theorems.hex_c8.hex_c4.Thm_SensitivityBaselineLossNumeric_phase0_mcert_6_8
import Theorems.hex_8f.hex_99.Thm_SensitivityBaselineLossNumeric_phase0_mcert_6_9
import Theorems.hex_a1.hex_89.Thm_SensitivityBaselineLossNumeric_phase0_mcert_7_7
import Theorems.hex_de.hex_41.Thm_SensitivityBaselineLossNumeric_phase0_mcert_7_8
import Theorems.hex_8b.hex_a1.Thm_SensitivityBaselineLossNumeric_phase0_mcert_7_9
import Theorems.hex_96.hex_eb.Thm_SensitivityBaselineLossNumeric_phase0_mcert_8_8
import Theorems.hex_81.hex_da.Thm_SensitivityBaselineLossNumeric_phase0_mcert_9_9

open SensitivityBaselineLossNumeric
set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem mc_0_7 : Certified phase0 input0 output0 0 7 phase0_mdual_0_7 := by decide +kernel
theorem mc_0_8 : Certified phase0 input0 output0 0 8 phase0_mdual_0_8 := by decide +kernel
theorem mc_0_9 : Certified phase0 input0 output0 0 9 phase0_mdual_0_9 := by decide +kernel
theorem mc_2_9 : Certified phase0 input0 output0 2 9 phase0_mdual_2_9 := by decide +kernel
theorem mc_5_9 : Certified phase0 input0 output0 5 9 phase0_mdual_5_9 := by decide +kernel
theorem mc_8_9 : Certified phase0 input0 output0 8 9 phase0_mdual_8_9 := by decide +kernel
theorem mc_0_10 : Certified phase0 input0 output0 0 10 phase0_mdual_0_10 := by decide +kernel
theorem mc_1_10 : Certified phase0 input0 output0 1 10 phase0_mdual_1_10 := by decide +kernel
theorem mc_2_10 : Certified phase0 input0 output0 2 10 phase0_mdual_2_10 := by decide +kernel
theorem mc_3_10 : Certified phase0 input0 output0 3 10 phase0_mdual_3_10 := by decide +kernel
theorem mc_4_10 : Certified phase0 input0 output0 4 10 phase0_mdual_4_10 := by decide +kernel
theorem mc_5_10 : Certified phase0 input0 output0 5 10 phase0_mdual_5_10 := by decide +kernel
theorem mc_6_10 : Certified phase0 input0 output0 6 10 phase0_mdual_6_10 := by decide +kernel
theorem mc_7_10 : Certified phase0 input0 output0 7 10 phase0_mdual_7_10 := by decide +kernel
theorem mc_8_10 : Certified phase0 input0 output0 8 10 phase0_mdual_8_10 := by decide +kernel
theorem mc_9_10 : Certified phase0 input0 output0 9 10 phase0_mdual_9_10 := by decide +kernel
theorem mc_10_10 : Certified phase0 input0 output0 10 10 phase0_mdual_10_10 := by decide +kernel
theorem mc_0_11 : Certified phase0 input0 output0 0 11 phase0_mdual_0_11 := by decide +kernel
theorem mc_1_11 : Certified phase0 input0 output0 1 11 phase0_mdual_1_11 := by decide +kernel
theorem mc_2_11 : Certified phase0 input0 output0 2 11 phase0_mdual_2_11 := by decide +kernel
theorem mc_3_11 : Certified phase0 input0 output0 3 11 phase0_mdual_3_11 := by decide +kernel
theorem mc_4_11 : Certified phase0 input0 output0 4 11 phase0_mdual_4_11 := by decide +kernel
theorem mc_5_11 : Certified phase0 input0 output0 5 11 phase0_mdual_5_11 := by decide +kernel
theorem mc_6_11 : Certified phase0 input0 output0 6 11 phase0_mdual_6_11 := by decide +kernel
theorem mc_7_11 : Certified phase0 input0 output0 7 11 phase0_mdual_7_11 := by decide +kernel
theorem mc_8_11 : Certified phase0 input0 output0 8 11 phase0_mdual_8_11 := by decide +kernel
theorem mc_9_11 : Certified phase0 input0 output0 9 11 phase0_mdual_9_11 := by decide +kernel
theorem mc_10_11 : Certified phase0 input0 output0 10 11 phase0_mdual_10_11 := by decide +kernel
theorem mc_11_11 : Certified phase0 input0 output0 11 11 phase0_mdual_11_11 := by decide +kernel

theorem solution (i j : Fin 12) (hij : i ≤ j) :
    ∃ table : ℕ → Dual, Certified phase0 input0 output0 i j table := by
  obtain ⟨a, ha⟩ := i
  obtain ⟨b, hb⟩ := j
  simp only [Fin.mk_le_mk] at hij
  interval_cases b <;> interval_cases a <;> (try omega)
  · exact ⟨_, phase0_mcert_0_0⟩
  · exact ⟨_, phase0_mcert_0_1⟩
  · exact ⟨_, phase0_mcert_1_1⟩
  · exact ⟨_, phase0_mcert_0_2⟩
  · exact ⟨_, phase0_mcert_1_2⟩
  · exact ⟨_, phase0_mcert_2_2⟩
  · exact ⟨_, phase0_mcert_0_3⟩
  · exact ⟨_, phase0_mcert_1_3⟩
  · exact ⟨_, phase0_mcert_2_3⟩
  · exact ⟨_, phase0_mcert_3_3⟩
  · exact ⟨_, phase0_mcert_0_4⟩
  · exact ⟨_, phase0_mcert_1_4⟩
  · exact ⟨_, phase0_mcert_2_4⟩
  · exact ⟨_, phase0_mcert_3_4⟩
  · exact ⟨_, phase0_mcert_4_4⟩
  · exact ⟨_, phase0_mcert_0_5⟩
  · exact ⟨_, phase0_mcert_1_5⟩
  · exact ⟨_, phase0_mcert_2_5⟩
  · exact ⟨_, phase0_mcert_3_5⟩
  · exact ⟨_, phase0_mcert_4_5⟩
  · exact ⟨_, phase0_mcert_5_5⟩
  · exact ⟨_, phase0_mcert_0_6⟩
  · exact ⟨_, phase0_mcert_1_6⟩
  · exact ⟨_, phase0_mcert_2_6⟩
  · exact ⟨_, phase0_mcert_3_6⟩
  · exact ⟨_, phase0_mcert_4_6⟩
  · exact ⟨_, phase0_mcert_5_6⟩
  · exact ⟨_, phase0_mcert_6_6⟩
  · exact ⟨_, mc_0_7⟩
  · exact ⟨_, phase0_mcert_1_7⟩
  · exact ⟨_, phase0_mcert_2_7⟩
  · exact ⟨_, phase0_mcert_3_7⟩
  · exact ⟨_, phase0_mcert_4_7⟩
  · exact ⟨_, phase0_mcert_5_7⟩
  · exact ⟨_, phase0_mcert_6_7⟩
  · exact ⟨_, phase0_mcert_7_7⟩
  · exact ⟨_, mc_0_8⟩
  · exact ⟨_, phase0_mcert_1_8⟩
  · exact ⟨_, phase0_mcert_2_8⟩
  · exact ⟨_, phase0_mcert_3_8⟩
  · exact ⟨_, phase0_mcert_4_8⟩
  · exact ⟨_, phase0_mcert_5_8⟩
  · exact ⟨_, phase0_mcert_6_8⟩
  · exact ⟨_, phase0_mcert_7_8⟩
  · exact ⟨_, phase0_mcert_8_8⟩
  · exact ⟨_, mc_0_9⟩
  · exact ⟨_, phase0_mcert_1_9⟩
  · exact ⟨_, mc_2_9⟩
  · exact ⟨_, phase0_mcert_3_9⟩
  · exact ⟨_, phase0_mcert_4_9⟩
  · exact ⟨_, mc_5_9⟩
  · exact ⟨_, phase0_mcert_6_9⟩
  · exact ⟨_, phase0_mcert_7_9⟩
  · exact ⟨_, mc_8_9⟩
  · exact ⟨_, phase0_mcert_9_9⟩
  · exact ⟨_, mc_0_10⟩
  · exact ⟨_, mc_1_10⟩
  · exact ⟨_, mc_2_10⟩
  · exact ⟨_, mc_3_10⟩
  · exact ⟨_, mc_4_10⟩
  · exact ⟨_, mc_5_10⟩
  · exact ⟨_, mc_6_10⟩
  · exact ⟨_, mc_7_10⟩
  · exact ⟨_, mc_8_10⟩
  · exact ⟨_, mc_9_10⟩
  · exact ⟨_, mc_10_10⟩
  · exact ⟨_, mc_0_11⟩
  · exact ⟨_, mc_1_11⟩
  · exact ⟨_, mc_2_11⟩
  · exact ⟨_, mc_3_11⟩
  · exact ⟨_, mc_4_11⟩
  · exact ⟨_, mc_5_11⟩
  · exact ⟨_, mc_6_11⟩
  · exact ⟨_, mc_7_11⟩
  · exact ⟨_, mc_8_11⟩
  · exact ⟨_, mc_9_11⟩
  · exact ⟨_, mc_10_11⟩
  · exact ⟨_, mc_11_11⟩
