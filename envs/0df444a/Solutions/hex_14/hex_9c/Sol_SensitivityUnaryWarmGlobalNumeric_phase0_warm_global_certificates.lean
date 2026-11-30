-- Prove2me | solution 1 for SensitivityUnaryWarmGlobalNumeric.phase0_warm_global_certificates
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-28T22:15:34.089068+00:00
-- url     : https://prove2.me/submissions/f6fcd91e-0640-4bc8-8101-7d4846ab0848

import Definitions.hex_c9.hex_e6.Def_Sensitivity214439_Phase0_Solutions_LiteralProfileData
import Definitions.hex_ae.hex_e6.Def_Sensitivity214439_Phase0_Solutions_LocalNumericRecurrence
import Definitions.hex_e0.hex_53.Def_Sensitivity214439_Phase0_Solutions_UnaryGainNumeric
import Definitions.hex_a4.hex_c8.Def_Sensitivity214439_Phase0_Solutions_UnaryWarmGlobalData
import Definitions.hex_12.hex_d6.Def_Sensitivity214439_Phase0_Solutions_UnaryWarmGlobalNumeric
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Theorems.hex_ea.hex_b4.Thm_SensitivityUnaryWarmGlobalNumeric_phase0_warm_a_0_5
import Theorems.hex_97.hex_f5.Thm_SensitivityUnaryWarmGlobalNumeric_phase0_warm_a_0_8
import Theorems.hex_2c.hex_ed.Thm_SensitivityUnaryWarmGlobalNumeric_phase0_warm_a_0_9
import Theorems.hex_f0.hex_ee.Thm_SensitivityUnaryWarmGlobalNumeric_phase0_warm_a_0_10
import Theorems.hex_c3.hex_71.Thm_SensitivityUnaryWarmGlobalNumeric_phase0_warm_a_0_11
import Theorems.hex_48.hex_50.Thm_SensitivityUnaryWarmGlobalNumeric_phase0_warm_a_1_8
import Theorems.hex_e6.hex_1f.Thm_SensitivityUnaryWarmGlobalNumeric_phase0_warm_a_1_10
import Theorems.hex_3f.hex_9d.Thm_SensitivityUnaryWarmGlobalNumeric_phase0_warm_a_1_11
import Theorems.hex_c4.hex_e0.Thm_SensitivityUnaryWarmGlobalNumeric_phase0_warm_a_2_8
import Theorems.hex_c0.hex_d7.Thm_SensitivityUnaryWarmGlobalNumeric_phase0_warm_a_2_9
import Theorems.hex_ec.hex_f2.Thm_SensitivityUnaryWarmGlobalNumeric_phase0_warm_a_2_10
import Theorems.hex_ec.hex_00.Thm_SensitivityUnaryWarmGlobalNumeric_phase0_warm_a_2_11
import Theorems.hex_54.hex_17.Thm_SensitivityUnaryWarmGlobalNumeric_phase0_warm_a_3_6
import Theorems.hex_b7.hex_06.Thm_SensitivityUnaryWarmGlobalNumeric_phase0_warm_a_3_7
import Theorems.hex_51.hex_76.Thm_SensitivityUnaryWarmGlobalNumeric_phase0_warm_a_3_8
import Theorems.hex_fa.hex_4a.Thm_SensitivityUnaryWarmGlobalNumeric_phase0_warm_a_3_9
import Theorems.hex_7e.hex_ba.Thm_SensitivityUnaryWarmGlobalNumeric_phase0_warm_a_3_10
import Theorems.hex_03.hex_7a.Thm_SensitivityUnaryWarmGlobalNumeric_phase0_warm_a_3_11
import Theorems.hex_63.hex_78.Thm_SensitivityUnaryWarmGlobalNumeric_phase0_warm_a_4_5
import Theorems.hex_31.hex_1e.Thm_SensitivityUnaryWarmGlobalNumeric_phase0_warm_a_4_6
import Theorems.hex_ca.hex_22.Thm_SensitivityUnaryWarmGlobalNumeric_phase0_warm_a_4_7
import Theorems.hex_3e.hex_f6.Thm_SensitivityUnaryWarmGlobalNumeric_phase0_warm_a_4_8
import Theorems.hex_3d.hex_f5.Thm_SensitivityUnaryWarmGlobalNumeric_phase0_warm_a_4_9
import Theorems.hex_c0.hex_4c.Thm_SensitivityUnaryWarmGlobalNumeric_phase0_warm_a_4_10
import Theorems.hex_1f.hex_ef.Thm_SensitivityUnaryWarmGlobalNumeric_phase0_warm_a_4_11
import Theorems.hex_39.hex_1f.Thm_SensitivityUnaryWarmGlobalNumeric_phase0_warm_a_5_6
import Theorems.hex_83.hex_94.Thm_SensitivityUnaryWarmGlobalNumeric_phase0_warm_a_5_8
import Theorems.hex_d3.hex_0e.Thm_SensitivityUnaryWarmGlobalNumeric_phase0_warm_a_5_9
import Theorems.hex_3d.hex_7f.Thm_SensitivityUnaryWarmGlobalNumeric_phase0_warm_a_5_10
import Theorems.hex_13.hex_e5.Thm_SensitivityUnaryWarmGlobalNumeric_phase0_warm_a_5_11
import Theorems.hex_7b.hex_32.Thm_SensitivityUnaryWarmGlobalNumeric_phase0_warm_a_6_6
import Theorems.hex_fe.hex_9e.Thm_SensitivityUnaryWarmGlobalNumeric_phase0_warm_a_6_7
import Theorems.hex_2f.hex_18.Thm_SensitivityUnaryWarmGlobalNumeric_phase0_warm_a_6_8
import Theorems.hex_8d.hex_91.Thm_SensitivityUnaryWarmGlobalNumeric_phase0_warm_a_6_9
import Theorems.hex_56.hex_13.Thm_SensitivityUnaryWarmGlobalNumeric_phase0_warm_a_6_10
import Theorems.hex_ae.hex_f8.Thm_SensitivityUnaryWarmGlobalNumeric_phase0_warm_a_6_11
import Theorems.hex_20.hex_13.Thm_SensitivityUnaryWarmGlobalNumeric_phase0_warm_a_7_8
import Theorems.hex_ed.hex_ba.Thm_SensitivityUnaryWarmGlobalNumeric_phase0_warm_a_7_9
import Theorems.hex_8a.hex_f4.Thm_SensitivityUnaryWarmGlobalNumeric_phase0_warm_a_7_10
import Theorems.hex_19.hex_29.Thm_SensitivityUnaryWarmGlobalNumeric_phase0_warm_a_7_11
import Theorems.hex_81.hex_7b.Thm_SensitivityUnaryWarmGlobalNumeric_phase0_warm_a_8_8
import Theorems.hex_e6.hex_12.Thm_SensitivityUnaryWarmGlobalNumeric_phase0_warm_a_8_9
import Theorems.hex_ce.hex_8d.Thm_SensitivityUnaryWarmGlobalNumeric_phase0_warm_a_8_10
import Theorems.hex_25.hex_c4.Thm_SensitivityUnaryWarmGlobalNumeric_phase0_warm_a_8_11
import Theorems.hex_f2.hex_19.Thm_SensitivityUnaryWarmGlobalNumeric_phase0_warm_a_9_9
import Theorems.hex_6e.hex_21.Thm_SensitivityUnaryWarmGlobalNumeric_phase0_warm_a_9_10
import Theorems.hex_a8.hex_da.Thm_SensitivityUnaryWarmGlobalNumeric_phase0_warm_a_9_11
import Theorems.hex_50.hex_47.Thm_SensitivityUnaryWarmGlobalNumeric_phase0_warm_a_10_10
import Theorems.hex_0f.hex_0c.Thm_SensitivityUnaryWarmGlobalNumeric_phase0_warm_a_10_11
import Theorems.hex_ae.hex_63.Thm_SensitivityUnaryWarmGlobalNumeric_phase0_warm_a_11_11

open SensitivityUnaryWarmGlobalNumeric
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem miss_1_5 : check SensitivityUnaryGainNumeric.phase0 SensitivityLiteralRay.rayData 1 5 prices_1_5
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 0 1 5) = true := by decide +kernel

theorem miss_2_5 : check SensitivityUnaryGainNumeric.phase0 SensitivityLiteralRay.rayData 2 5 prices_2_5
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 0 2 5) = true := by decide +kernel

theorem miss_3_5 : check SensitivityUnaryGainNumeric.phase0 SensitivityLiteralRay.rayData 3 5 prices_3_5
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 0 3 5) = true := by decide +kernel

theorem miss_5_5 : check SensitivityUnaryGainNumeric.phase0 SensitivityLiteralRay.rayData 5 5 prices_5_5
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 0 5 5) = true := by decide +kernel

theorem miss_0_6 : check SensitivityUnaryGainNumeric.phase0 SensitivityLiteralRay.rayData 0 6 prices_0_6
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 0 0 6) = true := by decide +kernel

theorem miss_1_6 : check SensitivityUnaryGainNumeric.phase0 SensitivityLiteralRay.rayData 1 6 prices_1_6
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 0 1 6) = true := by decide +kernel

theorem miss_2_6 : check SensitivityUnaryGainNumeric.phase0 SensitivityLiteralRay.rayData 2 6 prices_2_6
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 0 2 6) = true := by decide +kernel

theorem miss_0_7 : check SensitivityUnaryGainNumeric.phase0 SensitivityLiteralRay.rayData 0 7 prices_0_7
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 0 0 7) = true := by decide +kernel

theorem miss_1_7 : check SensitivityUnaryGainNumeric.phase0 SensitivityLiteralRay.rayData 1 7 prices_1_7
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 0 1 7) = true := by decide +kernel

theorem miss_2_7 : check SensitivityUnaryGainNumeric.phase0 SensitivityLiteralRay.rayData 2 7 prices_2_7
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 0 2 7) = true := by decide +kernel

theorem miss_5_7 : check SensitivityUnaryGainNumeric.phase0 SensitivityLiteralRay.rayData 5 7 prices_5_7
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 0 5 7) = true := by decide +kernel

theorem miss_7_7 : check SensitivityUnaryGainNumeric.phase0 SensitivityLiteralRay.rayData 7 7 prices_7_7
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 0 7 7) = true := by decide +kernel

theorem miss_1_9 : check SensitivityUnaryGainNumeric.phase0 SensitivityLiteralRay.rayData 1 9 prices_1_9
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 0 1 9) = true := by decide +kernel

theorem solution (i j : Fin 12) (hij : i ≤ j) (hj : 5 ≤ j.val) :
    check SensitivityUnaryGainNumeric.phase0 SensitivityLiteralRay.rayData i j (phase0Prices i j)
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 0 i.val j.val) = true := by
  obtain ⟨a, ha⟩ := i
  obtain ⟨b, hb⟩ := j
  simp only [Fin.mk_le_mk] at hij
  simp only at hj
  interval_cases b <;> (try omega) <;> interval_cases a <;> (try omega)
  · exact phase0_warm_a_0_5
  · exact miss_1_5
  · exact miss_2_5
  · exact miss_3_5
  · exact phase0_warm_a_4_5
  · exact miss_5_5
  · exact miss_0_6
  · exact miss_1_6
  · exact miss_2_6
  · exact phase0_warm_a_3_6
  · exact phase0_warm_a_4_6
  · exact phase0_warm_a_5_6
  · exact phase0_warm_a_6_6
  · exact miss_0_7
  · exact miss_1_7
  · exact miss_2_7
  · exact phase0_warm_a_3_7
  · exact phase0_warm_a_4_7
  · exact miss_5_7
  · exact phase0_warm_a_6_7
  · exact miss_7_7
  · exact phase0_warm_a_0_8
  · exact phase0_warm_a_1_8
  · exact phase0_warm_a_2_8
  · exact phase0_warm_a_3_8
  · exact phase0_warm_a_4_8
  · exact phase0_warm_a_5_8
  · exact phase0_warm_a_6_8
  · exact phase0_warm_a_7_8
  · exact phase0_warm_a_8_8
  · exact phase0_warm_a_0_9
  · exact miss_1_9
  · exact phase0_warm_a_2_9
  · exact phase0_warm_a_3_9
  · exact phase0_warm_a_4_9
  · exact phase0_warm_a_5_9
  · exact phase0_warm_a_6_9
  · exact phase0_warm_a_7_9
  · exact phase0_warm_a_8_9
  · exact phase0_warm_a_9_9
  · exact phase0_warm_a_0_10
  · exact phase0_warm_a_1_10
  · exact phase0_warm_a_2_10
  · exact phase0_warm_a_3_10
  · exact phase0_warm_a_4_10
  · exact phase0_warm_a_5_10
  · exact phase0_warm_a_6_10
  · exact phase0_warm_a_7_10
  · exact phase0_warm_a_8_10
  · exact phase0_warm_a_9_10
  · exact phase0_warm_a_10_10
  · exact phase0_warm_a_0_11
  · exact phase0_warm_a_1_11
  · exact phase0_warm_a_2_11
  · exact phase0_warm_a_3_11
  · exact phase0_warm_a_4_11
  · exact phase0_warm_a_5_11
  · exact phase0_warm_a_6_11
  · exact phase0_warm_a_7_11
  · exact phase0_warm_a_8_11
  · exact phase0_warm_a_9_11
  · exact phase0_warm_a_10_11
  · exact phase0_warm_a_11_11
