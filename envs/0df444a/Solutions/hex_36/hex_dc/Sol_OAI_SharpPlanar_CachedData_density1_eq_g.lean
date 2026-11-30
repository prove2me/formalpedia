-- Prove2me | solution 1 for OAI.SharpPlanar.CachedData.density1_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-09T18:44:26.867292+00:00
-- url     : https://prove2.me/submissions/3c29ce07-04fc-457b-b4ba-1d24e361a44b

import Mathlib
import Definitions.hex_8e.hex_a6.Def_OAIQ098G397
import Definitions.hex_70.hex_df.Def_OAIQ098G410
import Theorems.hex_6a.hex_28.Thm_OAI_SharpPlanar_CachedData_density1_r0_eq_g
import Theorems.hex_b3.hex_f6.Thm_OAI_SharpPlanar_CachedData_density1_r1_eq_g
import Theorems.hex_bb.hex_10.Thm_OAI_SharpPlanar_CachedData_density1_r2_eq_g
import Theorems.hex_fd.hex_2a.Thm_OAI_SharpPlanar_CachedData_density1_r3_eq_g
import Theorems.hex_81.hex_fd.Thm_OAI_SharpPlanar_CachedData_density1_r4_10_eq_g
import Theorems.hex_fd.hex_54.Thm_OAI_SharpPlanar_CachedData_density1_r4_11_eq_g
import Theorems.hex_6a.hex_96.Thm_OAI_SharpPlanar_CachedData_density1_r4_12_eq_g
import Theorems.hex_87.hex_02.Thm_OAI_SharpPlanar_CachedData_density1_r4_13_eq_g
import Theorems.hex_fd.hex_63.Thm_OAI_SharpPlanar_CachedData_density1_r4_14_eq_g
import Theorems.hex_45.hex_b9.Thm_OAI_SharpPlanar_CachedData_density1_r4_15_eq_g
import Theorems.hex_4b.hex_fb.Thm_OAI_SharpPlanar_CachedData_density1_r4_1_eq_g
import Theorems.hex_72.hex_62.Thm_OAI_SharpPlanar_CachedData_density1_r4_2_eq_g
import Theorems.hex_1b.hex_d9.Thm_OAI_SharpPlanar_CachedData_density1_r4_3_eq_g
import Theorems.hex_18.hex_c7.Thm_OAI_SharpPlanar_CachedData_density1_r4_4_eq_g
import Theorems.hex_3f.hex_74.Thm_OAI_SharpPlanar_CachedData_density1_r4_5_eq_g
import Theorems.hex_ed.hex_c0.Thm_OAI_SharpPlanar_CachedData_density1_r4_6_eq_g
import Theorems.hex_e2.hex_c3.Thm_OAI_SharpPlanar_CachedData_density1_r4_7_eq_g
import Theorems.hex_df.hex_31.Thm_OAI_SharpPlanar_CachedData_density1_r4_8_eq_g
import Theorems.hex_1a.hex_e0.Thm_OAI_SharpPlanar_CachedData_density1_r4_9_eq_g
import Theorems.hex_4e.hex_5b.Thm_OAI_SharpPlanar_CachedData_density1_r5_eq_g

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_TableDensity1Panel4
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite interval certificates for the planar Fourier construction

These rational enclosures certify the numerical bounds in the sharp planar
Fourier construction of OpenAI. All interval endpoints are exact integers.
-/

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid
lemma density1_r4_0_eq : ∀ k : Fin 16, density1Expr 4 0 k = density1_r4_0 k := by decide +kernel
lemma density1_r4_eq (i k : Fin 16) : density1Expr 4 i k = density1_r4 i k := by
  fin_cases i
  · exact density1_r4_0_eq k
  · exact density1_r4_1_eq_g k
  · exact density1_r4_2_eq_g k
  · exact density1_r4_3_eq_g k
  · exact density1_r4_4_eq_g k
  · exact density1_r4_5_eq_g k
  · exact density1_r4_6_eq_g k
  · exact density1_r4_7_eq_g k
  · exact density1_r4_8_eq_g k
  · exact density1_r4_9_eq_g k
  · exact density1_r4_10_eq_g k
  · exact density1_r4_11_eq_g k
  · exact density1_r4_12_eq_g k
  · exact density1_r4_13_eq_g k
  · exact density1_r4_14_eq_g k
  · exact density1_r4_15_eq_g k
end SharpPlanar.CachedData

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_TableDensityValues
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite interval certificates for the planar Fourier construction

These rational enclosures certify the numerical bounds in the sharp planar
Fourier construction of OpenAI. All interval endpoints are exact integers.
-/

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid
lemma density1_eq_g_oai (j : Fin 6) (i k : Fin 16) : density1Expr j i k = density1 j i k := by
  fin_cases j
  · exact density1_r0_eq_g i k
  · exact density1_r1_eq_g i k
  · exact density1_r2_eq_g i k
  · exact density1_r3_eq_g i k
  · exact density1_r4_eq i k
  · exact density1_r5_eq_g i k
end SharpPlanar.CachedData

end OAI
end

theorem solution : type_of% @OAI.SharpPlanar.CachedData.density1_eq_g_oai := @OAI.SharpPlanar.CachedData.density1_eq_g_oai
