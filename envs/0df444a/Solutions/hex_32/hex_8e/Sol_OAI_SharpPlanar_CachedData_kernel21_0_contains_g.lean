-- Prove2me | solution 1 for OAI.SharpPlanar.CachedData.kernel21_0_contains_g
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-09T05:14:38.174215+00:00
-- url     : https://prove2.me/submissions/703f4cce-e797-4e6a-97bb-9bba4403afbc

import Mathlib
import Definitions.hex_21.hex_2f.Def_OAIQ098G072
import Definitions.hex_15.hex_ea.Def_OAIQ098G083
import Definitions.hex_ac.hex_f8.Def_OAIQ098G567
import Definitions.hex_45.hex_4f.Def_OAIQ098G1410
import Definitions.hex_de.hex_f2.Def_OAIQ098G1599
import Definitions.hex_f2.hex_12.Def_OAIQ098G1600
import Theorems.hex_0f.hex_8f.Thm_OAI_SharpPlanar_CachedData_trans18_contains_g
import Theorems.hex_5b.hex_e7.Thm_OAI_SharpPlanar_CachedData_transStep_contains_g
import Theorems.hex_e8.hex_8a.Thm_OAI_SharpPlanar_IntegerBasis_pointLambda_eq_g
import Theorems.hex_42.hex_df.Thm_OAI_SharpPlanar_IntegerGrid_gridRows_contains_g
import Theorems.hex_c1.hex_84.Thm_OAI_SharpPlanar_IntegerIntervals_CBox_contains_mul_g

section
-- module Solutions.OAIQ098_PP.PlanarPacking_BasisIntervals
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.IntegerBasis
open IntegerIntervals

lemma exp_transformed_step {p q : CBox} {t : ℝ} {n : ℕ}
    (hp : p.Contains (Complex.exp (Complex.I*Real.pi*z t*n)))
    (hq : q.Contains (Complex.exp (Complex.I*Real.pi*z t))) :
    (p.mul q).Contains (Complex.exp (Complex.I*Real.pi*z t*(n+1))) := by
  have hh := CBox.contains_mul_g hp hq
  rw [← Complex.exp_add] at hh
  convert hh using 1
  all_goals try with_reducible_and_instances rfl
  congr 1
  ring

end SharpPlanar.IntegerBasis

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_TransformedPowers20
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
open IntegerIntervals IntegerBasis IntegerGrid IntegerAlpha IntegerCompact
lemma trans19_r0_0_eq : ∀ k : Fin 16, trans19Expr 0 0 k = trans19_r0_0 k := by decide +kernel
lemma trans19_r0_1_eq : ∀ k : Fin 16, trans19Expr 0 1 k = trans19_r0_1 k := by decide +kernel
lemma trans19_r0_2_eq : ∀ k : Fin 16, trans19Expr 0 2 k = trans19_r0_2 k := by decide +kernel
lemma trans19_r0_3_eq : ∀ k : Fin 16, trans19Expr 0 3 k = trans19_r0_3 k := by decide +kernel
lemma trans19_r0_4_eq : ∀ k : Fin 16, trans19Expr 0 4 k = trans19_r0_4 k := by decide +kernel
lemma trans19_r0_5_eq : ∀ k : Fin 16, trans19Expr 0 5 k = trans19_r0_5 k := by decide +kernel
lemma trans19_r0_6_eq : ∀ k : Fin 16, trans19Expr 0 6 k = trans19_r0_6 k := by decide +kernel
lemma trans19_r0_7_eq : ∀ k : Fin 16, trans19Expr 0 7 k = trans19_r0_7 k := by decide +kernel
lemma trans19_r0_8_eq : ∀ k : Fin 16, trans19Expr 0 8 k = trans19_r0_8 k := by decide +kernel
lemma trans19_r0_9_eq : ∀ k : Fin 16, trans19Expr 0 9 k = trans19_r0_9 k := by decide +kernel
lemma trans19_r0_10_eq : ∀ k : Fin 16, trans19Expr 0 10 k = trans19_r0_10 k := by decide +kernel
lemma trans19_r0_11_eq : ∀ k : Fin 16, trans19Expr 0 11 k = trans19_r0_11 k := by decide +kernel
lemma trans19_r0_12_eq : ∀ k : Fin 16, trans19Expr 0 12 k = trans19_r0_12 k := by decide +kernel
lemma trans19_r0_13_eq : ∀ k : Fin 16, trans19Expr 0 13 k = trans19_r0_13 k := by decide +kernel
lemma trans19_r0_14_eq : ∀ k : Fin 16, trans19Expr 0 14 k = trans19_r0_14 k := by decide +kernel
lemma trans19_r0_15_eq : ∀ k : Fin 16, trans19Expr 0 15 k = trans19_r0_15 k := by decide +kernel
lemma trans19_r0_eq (i k : Fin 16) : trans19Expr 0 i k = trans19_r0 i k := by
  fin_cases i
  · exact trans19_r0_0_eq k
  · exact trans19_r0_1_eq k
  · exact trans19_r0_2_eq k
  · exact trans19_r0_3_eq k
  · exact trans19_r0_4_eq k
  · exact trans19_r0_5_eq k
  · exact trans19_r0_6_eq k
  · exact trans19_r0_7_eq k
  · exact trans19_r0_8_eq k
  · exact trans19_r0_9_eq k
  · exact trans19_r0_10_eq k
  · exact trans19_r0_11_eq k
  · exact trans19_r0_12_eq k
  · exact trans19_r0_13_eq k
  · exact trans19_r0_14_eq k
  · exact trans19_r0_15_eq k
lemma trans19_r1_0_eq : ∀ k : Fin 16, trans19Expr 1 0 k = trans19_r1_0 k := by decide +kernel
lemma trans19_r1_1_eq : ∀ k : Fin 16, trans19Expr 1 1 k = trans19_r1_1 k := by decide +kernel
lemma trans19_r1_2_eq : ∀ k : Fin 16, trans19Expr 1 2 k = trans19_r1_2 k := by decide +kernel
lemma trans19_r1_3_eq : ∀ k : Fin 16, trans19Expr 1 3 k = trans19_r1_3 k := by decide +kernel
lemma trans19_r1_4_eq : ∀ k : Fin 16, trans19Expr 1 4 k = trans19_r1_4 k := by decide +kernel
lemma trans19_r1_5_eq : ∀ k : Fin 16, trans19Expr 1 5 k = trans19_r1_5 k := by decide +kernel
lemma trans19_r1_6_eq : ∀ k : Fin 16, trans19Expr 1 6 k = trans19_r1_6 k := by decide +kernel
lemma trans19_r1_7_eq : ∀ k : Fin 16, trans19Expr 1 7 k = trans19_r1_7 k := by decide +kernel
lemma trans19_r1_8_eq : ∀ k : Fin 16, trans19Expr 1 8 k = trans19_r1_8 k := by decide +kernel
lemma trans19_r1_9_eq : ∀ k : Fin 16, trans19Expr 1 9 k = trans19_r1_9 k := by decide +kernel
lemma trans19_r1_10_eq : ∀ k : Fin 16, trans19Expr 1 10 k = trans19_r1_10 k := by decide +kernel
lemma trans19_r1_11_eq : ∀ k : Fin 16, trans19Expr 1 11 k = trans19_r1_11 k := by decide +kernel
lemma trans19_r1_12_eq : ∀ k : Fin 16, trans19Expr 1 12 k = trans19_r1_12 k := by decide +kernel
lemma trans19_r1_13_eq : ∀ k : Fin 16, trans19Expr 1 13 k = trans19_r1_13 k := by decide +kernel
lemma trans19_r1_14_eq : ∀ k : Fin 16, trans19Expr 1 14 k = trans19_r1_14 k := by decide +kernel
lemma trans19_r1_15_eq : ∀ k : Fin 16, trans19Expr 1 15 k = trans19_r1_15 k := by decide +kernel
lemma trans19_r1_eq (i k : Fin 16) : trans19Expr 1 i k = trans19_r1 i k := by
  fin_cases i
  · exact trans19_r1_0_eq k
  · exact trans19_r1_1_eq k
  · exact trans19_r1_2_eq k
  · exact trans19_r1_3_eq k
  · exact trans19_r1_4_eq k
  · exact trans19_r1_5_eq k
  · exact trans19_r1_6_eq k
  · exact trans19_r1_7_eq k
  · exact trans19_r1_8_eq k
  · exact trans19_r1_9_eq k
  · exact trans19_r1_10_eq k
  · exact trans19_r1_11_eq k
  · exact trans19_r1_12_eq k
  · exact trans19_r1_13_eq k
  · exact trans19_r1_14_eq k
  · exact trans19_r1_15_eq k
lemma trans19_r2_0_eq : ∀ k : Fin 16, trans19Expr 2 0 k = trans19_r2_0 k := by decide +kernel
lemma trans19_r2_1_eq : ∀ k : Fin 16, trans19Expr 2 1 k = trans19_r2_1 k := by decide +kernel
lemma trans19_r2_2_eq : ∀ k : Fin 16, trans19Expr 2 2 k = trans19_r2_2 k := by decide +kernel
lemma trans19_r2_3_eq : ∀ k : Fin 16, trans19Expr 2 3 k = trans19_r2_3 k := by decide +kernel
lemma trans19_r2_4_eq : ∀ k : Fin 16, trans19Expr 2 4 k = trans19_r2_4 k := by decide +kernel
lemma trans19_r2_5_eq : ∀ k : Fin 16, trans19Expr 2 5 k = trans19_r2_5 k := by decide +kernel
lemma trans19_r2_6_eq : ∀ k : Fin 16, trans19Expr 2 6 k = trans19_r2_6 k := by decide +kernel
lemma trans19_r2_7_eq : ∀ k : Fin 16, trans19Expr 2 7 k = trans19_r2_7 k := by decide +kernel
lemma trans19_r2_8_eq : ∀ k : Fin 16, trans19Expr 2 8 k = trans19_r2_8 k := by decide +kernel
lemma trans19_r2_9_eq : ∀ k : Fin 16, trans19Expr 2 9 k = trans19_r2_9 k := by decide +kernel
lemma trans19_r2_10_eq : ∀ k : Fin 16, trans19Expr 2 10 k = trans19_r2_10 k := by decide +kernel
lemma trans19_r2_11_eq : ∀ k : Fin 16, trans19Expr 2 11 k = trans19_r2_11 k := by decide +kernel
lemma trans19_r2_12_eq : ∀ k : Fin 16, trans19Expr 2 12 k = trans19_r2_12 k := by decide +kernel
lemma trans19_r2_13_eq : ∀ k : Fin 16, trans19Expr 2 13 k = trans19_r2_13 k := by decide +kernel
lemma trans19_r2_14_eq : ∀ k : Fin 16, trans19Expr 2 14 k = trans19_r2_14 k := by decide +kernel
lemma trans19_r2_15_eq : ∀ k : Fin 16, trans19Expr 2 15 k = trans19_r2_15 k := by decide +kernel
lemma trans19_r2_eq (i k : Fin 16) : trans19Expr 2 i k = trans19_r2 i k := by
  fin_cases i
  · exact trans19_r2_0_eq k
  · exact trans19_r2_1_eq k
  · exact trans19_r2_2_eq k
  · exact trans19_r2_3_eq k
  · exact trans19_r2_4_eq k
  · exact trans19_r2_5_eq k
  · exact trans19_r2_6_eq k
  · exact trans19_r2_7_eq k
  · exact trans19_r2_8_eq k
  · exact trans19_r2_9_eq k
  · exact trans19_r2_10_eq k
  · exact trans19_r2_11_eq k
  · exact trans19_r2_12_eq k
  · exact trans19_r2_13_eq k
  · exact trans19_r2_14_eq k
  · exact trans19_r2_15_eq k
lemma trans19_r3_0_eq : ∀ k : Fin 16, trans19Expr 3 0 k = trans19_r3_0 k := by decide +kernel
lemma trans19_r3_1_eq : ∀ k : Fin 16, trans19Expr 3 1 k = trans19_r3_1 k := by decide +kernel
lemma trans19_r3_2_eq : ∀ k : Fin 16, trans19Expr 3 2 k = trans19_r3_2 k := by decide +kernel
lemma trans19_r3_3_eq : ∀ k : Fin 16, trans19Expr 3 3 k = trans19_r3_3 k := by decide +kernel
lemma trans19_r3_4_eq : ∀ k : Fin 16, trans19Expr 3 4 k = trans19_r3_4 k := by decide +kernel
lemma trans19_r3_5_eq : ∀ k : Fin 16, trans19Expr 3 5 k = trans19_r3_5 k := by decide +kernel
lemma trans19_r3_6_eq : ∀ k : Fin 16, trans19Expr 3 6 k = trans19_r3_6 k := by decide +kernel
lemma trans19_r3_7_eq : ∀ k : Fin 16, trans19Expr 3 7 k = trans19_r3_7 k := by decide +kernel
lemma trans19_r3_8_eq : ∀ k : Fin 16, trans19Expr 3 8 k = trans19_r3_8 k := by decide +kernel
lemma trans19_r3_9_eq : ∀ k : Fin 16, trans19Expr 3 9 k = trans19_r3_9 k := by decide +kernel
lemma trans19_r3_10_eq : ∀ k : Fin 16, trans19Expr 3 10 k = trans19_r3_10 k := by decide +kernel
lemma trans19_r3_11_eq : ∀ k : Fin 16, trans19Expr 3 11 k = trans19_r3_11 k := by decide +kernel
lemma trans19_r3_12_eq : ∀ k : Fin 16, trans19Expr 3 12 k = trans19_r3_12 k := by decide +kernel
lemma trans19_r3_13_eq : ∀ k : Fin 16, trans19Expr 3 13 k = trans19_r3_13 k := by decide +kernel
lemma trans19_r3_14_eq : ∀ k : Fin 16, trans19Expr 3 14 k = trans19_r3_14 k := by decide +kernel
lemma trans19_r3_15_eq : ∀ k : Fin 16, trans19Expr 3 15 k = trans19_r3_15 k := by decide +kernel
lemma trans19_r3_eq (i k : Fin 16) : trans19Expr 3 i k = trans19_r3 i k := by
  fin_cases i
  · exact trans19_r3_0_eq k
  · exact trans19_r3_1_eq k
  · exact trans19_r3_2_eq k
  · exact trans19_r3_3_eq k
  · exact trans19_r3_4_eq k
  · exact trans19_r3_5_eq k
  · exact trans19_r3_6_eq k
  · exact trans19_r3_7_eq k
  · exact trans19_r3_8_eq k
  · exact trans19_r3_9_eq k
  · exact trans19_r3_10_eq k
  · exact trans19_r3_11_eq k
  · exact trans19_r3_12_eq k
  · exact trans19_r3_13_eq k
  · exact trans19_r3_14_eq k
  · exact trans19_r3_15_eq k
lemma trans19_r4_0_eq : ∀ k : Fin 16, trans19Expr 4 0 k = trans19_r4_0 k := by decide +kernel
lemma trans19_r4_1_eq : ∀ k : Fin 16, trans19Expr 4 1 k = trans19_r4_1 k := by decide +kernel
lemma trans19_r4_2_eq : ∀ k : Fin 16, trans19Expr 4 2 k = trans19_r4_2 k := by decide +kernel
lemma trans19_r4_3_eq : ∀ k : Fin 16, trans19Expr 4 3 k = trans19_r4_3 k := by decide +kernel
lemma trans19_r4_4_eq : ∀ k : Fin 16, trans19Expr 4 4 k = trans19_r4_4 k := by decide +kernel
lemma trans19_r4_5_eq : ∀ k : Fin 16, trans19Expr 4 5 k = trans19_r4_5 k := by decide +kernel
lemma trans19_r4_6_eq : ∀ k : Fin 16, trans19Expr 4 6 k = trans19_r4_6 k := by decide +kernel
lemma trans19_r4_7_eq : ∀ k : Fin 16, trans19Expr 4 7 k = trans19_r4_7 k := by decide +kernel
lemma trans19_r4_8_eq : ∀ k : Fin 16, trans19Expr 4 8 k = trans19_r4_8 k := by decide +kernel
lemma trans19_r4_9_eq : ∀ k : Fin 16, trans19Expr 4 9 k = trans19_r4_9 k := by decide +kernel
lemma trans19_r4_10_eq : ∀ k : Fin 16, trans19Expr 4 10 k = trans19_r4_10 k := by decide +kernel
lemma trans19_r4_11_eq : ∀ k : Fin 16, trans19Expr 4 11 k = trans19_r4_11 k := by decide +kernel
lemma trans19_r4_12_eq : ∀ k : Fin 16, trans19Expr 4 12 k = trans19_r4_12 k := by decide +kernel
lemma trans19_r4_13_eq : ∀ k : Fin 16, trans19Expr 4 13 k = trans19_r4_13 k := by decide +kernel
lemma trans19_r4_14_eq : ∀ k : Fin 16, trans19Expr 4 14 k = trans19_r4_14 k := by decide +kernel
lemma trans19_r4_15_eq : ∀ k : Fin 16, trans19Expr 4 15 k = trans19_r4_15 k := by decide +kernel
lemma trans19_r4_eq (i k : Fin 16) : trans19Expr 4 i k = trans19_r4 i k := by
  fin_cases i
  · exact trans19_r4_0_eq k
  · exact trans19_r4_1_eq k
  · exact trans19_r4_2_eq k
  · exact trans19_r4_3_eq k
  · exact trans19_r4_4_eq k
  · exact trans19_r4_5_eq k
  · exact trans19_r4_6_eq k
  · exact trans19_r4_7_eq k
  · exact trans19_r4_8_eq k
  · exact trans19_r4_9_eq k
  · exact trans19_r4_10_eq k
  · exact trans19_r4_11_eq k
  · exact trans19_r4_12_eq k
  · exact trans19_r4_13_eq k
  · exact trans19_r4_14_eq k
  · exact trans19_r4_15_eq k
lemma trans19_r5_0_eq : ∀ k : Fin 16, trans19Expr 5 0 k = trans19_r5_0 k := by decide +kernel
lemma trans19_r5_1_eq : ∀ k : Fin 16, trans19Expr 5 1 k = trans19_r5_1 k := by decide +kernel
lemma trans19_r5_2_eq : ∀ k : Fin 16, trans19Expr 5 2 k = trans19_r5_2 k := by decide +kernel
lemma trans19_r5_3_eq : ∀ k : Fin 16, trans19Expr 5 3 k = trans19_r5_3 k := by decide +kernel
lemma trans19_r5_4_eq : ∀ k : Fin 16, trans19Expr 5 4 k = trans19_r5_4 k := by decide +kernel
lemma trans19_r5_5_eq : ∀ k : Fin 16, trans19Expr 5 5 k = trans19_r5_5 k := by decide +kernel
lemma trans19_r5_6_eq : ∀ k : Fin 16, trans19Expr 5 6 k = trans19_r5_6 k := by decide +kernel
lemma trans19_r5_7_eq : ∀ k : Fin 16, trans19Expr 5 7 k = trans19_r5_7 k := by decide +kernel
lemma trans19_r5_8_eq : ∀ k : Fin 16, trans19Expr 5 8 k = trans19_r5_8 k := by decide +kernel
lemma trans19_r5_9_eq : ∀ k : Fin 16, trans19Expr 5 9 k = trans19_r5_9 k := by decide +kernel
lemma trans19_r5_10_eq : ∀ k : Fin 16, trans19Expr 5 10 k = trans19_r5_10 k := by decide +kernel
lemma trans19_r5_11_eq : ∀ k : Fin 16, trans19Expr 5 11 k = trans19_r5_11 k := by decide +kernel
lemma trans19_r5_12_eq : ∀ k : Fin 16, trans19Expr 5 12 k = trans19_r5_12 k := by decide +kernel
lemma trans19_r5_13_eq : ∀ k : Fin 16, trans19Expr 5 13 k = trans19_r5_13 k := by decide +kernel
lemma trans19_r5_14_eq : ∀ k : Fin 16, trans19Expr 5 14 k = trans19_r5_14 k := by decide +kernel
lemma trans19_r5_15_eq : ∀ k : Fin 16, trans19Expr 5 15 k = trans19_r5_15 k := by decide +kernel
lemma trans19_r5_eq (i k : Fin 16) : trans19Expr 5 i k = trans19_r5 i k := by
  fin_cases i
  · exact trans19_r5_0_eq k
  · exact trans19_r5_1_eq k
  · exact trans19_r5_2_eq k
  · exact trans19_r5_3_eq k
  · exact trans19_r5_4_eq k
  · exact trans19_r5_5_eq k
  · exact trans19_r5_6_eq k
  · exact trans19_r5_7_eq k
  · exact trans19_r5_8_eq k
  · exact trans19_r5_9_eq k
  · exact trans19_r5_10_eq k
  · exact trans19_r5_11_eq k
  · exact trans19_r5_12_eq k
  · exact trans19_r5_13_eq k
  · exact trans19_r5_14_eq k
  · exact trans19_r5_15_eq k
lemma trans19_eq (j : Fin 6) (i k : Fin 16) : trans19Expr j i k = trans19 j i k := by
  fin_cases j
  · exact trans19_r0_eq i k
  · exact trans19_r1_eq i k
  · exact trans19_r2_eq i k
  · exact trans19_r3_eq i k
  · exact trans19_r4_eq i k
  · exact trans19_r5_eq i k
lemma trans19_contains (j : Fin 6) (i k : Fin 16) :
    (trans19 j i k).Contains (Complex.exp (Complex.I*Real.pi*z (quadraturePoint j.val (16*i.val+k.val))*(19:ℕ))) := by
  rw [← trans19_eq]
  unfold trans19Expr
  convert exp_transformed_step (trans18_contains_g j i k) (transStep_contains_g j i k) using 1 <;> first | (with_reducible_and_instances rfl) | (norm_num)
lemma trans20_r0_0_eq : ∀ k : Fin 16, trans20Expr 0 0 k = trans20_r0_0 k := by decide +kernel
lemma trans20_r0_1_eq : ∀ k : Fin 16, trans20Expr 0 1 k = trans20_r0_1 k := by decide +kernel
lemma trans20_r0_2_eq : ∀ k : Fin 16, trans20Expr 0 2 k = trans20_r0_2 k := by decide +kernel
lemma trans20_r0_3_eq : ∀ k : Fin 16, trans20Expr 0 3 k = trans20_r0_3 k := by decide +kernel
lemma trans20_r0_4_eq : ∀ k : Fin 16, trans20Expr 0 4 k = trans20_r0_4 k := by decide +kernel
lemma trans20_r0_5_eq : ∀ k : Fin 16, trans20Expr 0 5 k = trans20_r0_5 k := by decide +kernel
lemma trans20_r0_6_eq : ∀ k : Fin 16, trans20Expr 0 6 k = trans20_r0_6 k := by decide +kernel
lemma trans20_r0_7_eq : ∀ k : Fin 16, trans20Expr 0 7 k = trans20_r0_7 k := by decide +kernel
lemma trans20_r0_8_eq : ∀ k : Fin 16, trans20Expr 0 8 k = trans20_r0_8 k := by decide +kernel
lemma trans20_r0_9_eq : ∀ k : Fin 16, trans20Expr 0 9 k = trans20_r0_9 k := by decide +kernel
lemma trans20_r0_10_eq : ∀ k : Fin 16, trans20Expr 0 10 k = trans20_r0_10 k := by decide +kernel
lemma trans20_r0_11_eq : ∀ k : Fin 16, trans20Expr 0 11 k = trans20_r0_11 k := by decide +kernel
lemma trans20_r0_12_eq : ∀ k : Fin 16, trans20Expr 0 12 k = trans20_r0_12 k := by decide +kernel
lemma trans20_r0_13_eq : ∀ k : Fin 16, trans20Expr 0 13 k = trans20_r0_13 k := by decide +kernel
lemma trans20_r0_14_eq : ∀ k : Fin 16, trans20Expr 0 14 k = trans20_r0_14 k := by decide +kernel
lemma trans20_r0_15_eq : ∀ k : Fin 16, trans20Expr 0 15 k = trans20_r0_15 k := by decide +kernel
lemma trans20_r0_eq (i k : Fin 16) : trans20Expr 0 i k = trans20_r0 i k := by
  fin_cases i
  · exact trans20_r0_0_eq k
  · exact trans20_r0_1_eq k
  · exact trans20_r0_2_eq k
  · exact trans20_r0_3_eq k
  · exact trans20_r0_4_eq k
  · exact trans20_r0_5_eq k
  · exact trans20_r0_6_eq k
  · exact trans20_r0_7_eq k
  · exact trans20_r0_8_eq k
  · exact trans20_r0_9_eq k
  · exact trans20_r0_10_eq k
  · exact trans20_r0_11_eq k
  · exact trans20_r0_12_eq k
  · exact trans20_r0_13_eq k
  · exact trans20_r0_14_eq k
  · exact trans20_r0_15_eq k
lemma trans20_r1_0_eq : ∀ k : Fin 16, trans20Expr 1 0 k = trans20_r1_0 k := by decide +kernel
lemma trans20_r1_1_eq : ∀ k : Fin 16, trans20Expr 1 1 k = trans20_r1_1 k := by decide +kernel
lemma trans20_r1_2_eq : ∀ k : Fin 16, trans20Expr 1 2 k = trans20_r1_2 k := by decide +kernel
lemma trans20_r1_3_eq : ∀ k : Fin 16, trans20Expr 1 3 k = trans20_r1_3 k := by decide +kernel
lemma trans20_r1_4_eq : ∀ k : Fin 16, trans20Expr 1 4 k = trans20_r1_4 k := by decide +kernel
lemma trans20_r1_5_eq : ∀ k : Fin 16, trans20Expr 1 5 k = trans20_r1_5 k := by decide +kernel
lemma trans20_r1_6_eq : ∀ k : Fin 16, trans20Expr 1 6 k = trans20_r1_6 k := by decide +kernel
lemma trans20_r1_7_eq : ∀ k : Fin 16, trans20Expr 1 7 k = trans20_r1_7 k := by decide +kernel
lemma trans20_r1_8_eq : ∀ k : Fin 16, trans20Expr 1 8 k = trans20_r1_8 k := by decide +kernel
lemma trans20_r1_9_eq : ∀ k : Fin 16, trans20Expr 1 9 k = trans20_r1_9 k := by decide +kernel
lemma trans20_r1_10_eq : ∀ k : Fin 16, trans20Expr 1 10 k = trans20_r1_10 k := by decide +kernel
lemma trans20_r1_11_eq : ∀ k : Fin 16, trans20Expr 1 11 k = trans20_r1_11 k := by decide +kernel
lemma trans20_r1_12_eq : ∀ k : Fin 16, trans20Expr 1 12 k = trans20_r1_12 k := by decide +kernel
lemma trans20_r1_13_eq : ∀ k : Fin 16, trans20Expr 1 13 k = trans20_r1_13 k := by decide +kernel
lemma trans20_r1_14_eq : ∀ k : Fin 16, trans20Expr 1 14 k = trans20_r1_14 k := by decide +kernel
lemma trans20_r1_15_eq : ∀ k : Fin 16, trans20Expr 1 15 k = trans20_r1_15 k := by decide +kernel
lemma trans20_r1_eq (i k : Fin 16) : trans20Expr 1 i k = trans20_r1 i k := by
  fin_cases i
  · exact trans20_r1_0_eq k
  · exact trans20_r1_1_eq k
  · exact trans20_r1_2_eq k
  · exact trans20_r1_3_eq k
  · exact trans20_r1_4_eq k
  · exact trans20_r1_5_eq k
  · exact trans20_r1_6_eq k
  · exact trans20_r1_7_eq k
  · exact trans20_r1_8_eq k
  · exact trans20_r1_9_eq k
  · exact trans20_r1_10_eq k
  · exact trans20_r1_11_eq k
  · exact trans20_r1_12_eq k
  · exact trans20_r1_13_eq k
  · exact trans20_r1_14_eq k
  · exact trans20_r1_15_eq k
lemma trans20_r2_0_eq : ∀ k : Fin 16, trans20Expr 2 0 k = trans20_r2_0 k := by decide +kernel
lemma trans20_r2_1_eq : ∀ k : Fin 16, trans20Expr 2 1 k = trans20_r2_1 k := by decide +kernel
lemma trans20_r2_2_eq : ∀ k : Fin 16, trans20Expr 2 2 k = trans20_r2_2 k := by decide +kernel
lemma trans20_r2_3_eq : ∀ k : Fin 16, trans20Expr 2 3 k = trans20_r2_3 k := by decide +kernel
lemma trans20_r2_4_eq : ∀ k : Fin 16, trans20Expr 2 4 k = trans20_r2_4 k := by decide +kernel
lemma trans20_r2_5_eq : ∀ k : Fin 16, trans20Expr 2 5 k = trans20_r2_5 k := by decide +kernel
lemma trans20_r2_6_eq : ∀ k : Fin 16, trans20Expr 2 6 k = trans20_r2_6 k := by decide +kernel
lemma trans20_r2_7_eq : ∀ k : Fin 16, trans20Expr 2 7 k = trans20_r2_7 k := by decide +kernel
lemma trans20_r2_8_eq : ∀ k : Fin 16, trans20Expr 2 8 k = trans20_r2_8 k := by decide +kernel
lemma trans20_r2_9_eq : ∀ k : Fin 16, trans20Expr 2 9 k = trans20_r2_9 k := by decide +kernel
lemma trans20_r2_10_eq : ∀ k : Fin 16, trans20Expr 2 10 k = trans20_r2_10 k := by decide +kernel
lemma trans20_r2_11_eq : ∀ k : Fin 16, trans20Expr 2 11 k = trans20_r2_11 k := by decide +kernel
lemma trans20_r2_12_eq : ∀ k : Fin 16, trans20Expr 2 12 k = trans20_r2_12 k := by decide +kernel
lemma trans20_r2_13_eq : ∀ k : Fin 16, trans20Expr 2 13 k = trans20_r2_13 k := by decide +kernel
lemma trans20_r2_14_eq : ∀ k : Fin 16, trans20Expr 2 14 k = trans20_r2_14 k := by decide +kernel
lemma trans20_r2_15_eq : ∀ k : Fin 16, trans20Expr 2 15 k = trans20_r2_15 k := by decide +kernel
lemma trans20_r2_eq (i k : Fin 16) : trans20Expr 2 i k = trans20_r2 i k := by
  fin_cases i
  · exact trans20_r2_0_eq k
  · exact trans20_r2_1_eq k
  · exact trans20_r2_2_eq k
  · exact trans20_r2_3_eq k
  · exact trans20_r2_4_eq k
  · exact trans20_r2_5_eq k
  · exact trans20_r2_6_eq k
  · exact trans20_r2_7_eq k
  · exact trans20_r2_8_eq k
  · exact trans20_r2_9_eq k
  · exact trans20_r2_10_eq k
  · exact trans20_r2_11_eq k
  · exact trans20_r2_12_eq k
  · exact trans20_r2_13_eq k
  · exact trans20_r2_14_eq k
  · exact trans20_r2_15_eq k
lemma trans20_r3_0_eq : ∀ k : Fin 16, trans20Expr 3 0 k = trans20_r3_0 k := by decide +kernel
lemma trans20_r3_1_eq : ∀ k : Fin 16, trans20Expr 3 1 k = trans20_r3_1 k := by decide +kernel
lemma trans20_r3_2_eq : ∀ k : Fin 16, trans20Expr 3 2 k = trans20_r3_2 k := by decide +kernel
lemma trans20_r3_3_eq : ∀ k : Fin 16, trans20Expr 3 3 k = trans20_r3_3 k := by decide +kernel
lemma trans20_r3_4_eq : ∀ k : Fin 16, trans20Expr 3 4 k = trans20_r3_4 k := by decide +kernel
lemma trans20_r3_5_eq : ∀ k : Fin 16, trans20Expr 3 5 k = trans20_r3_5 k := by decide +kernel
lemma trans20_r3_6_eq : ∀ k : Fin 16, trans20Expr 3 6 k = trans20_r3_6 k := by decide +kernel
lemma trans20_r3_7_eq : ∀ k : Fin 16, trans20Expr 3 7 k = trans20_r3_7 k := by decide +kernel
lemma trans20_r3_8_eq : ∀ k : Fin 16, trans20Expr 3 8 k = trans20_r3_8 k := by decide +kernel
lemma trans20_r3_9_eq : ∀ k : Fin 16, trans20Expr 3 9 k = trans20_r3_9 k := by decide +kernel
lemma trans20_r3_10_eq : ∀ k : Fin 16, trans20Expr 3 10 k = trans20_r3_10 k := by decide +kernel
lemma trans20_r3_11_eq : ∀ k : Fin 16, trans20Expr 3 11 k = trans20_r3_11 k := by decide +kernel
lemma trans20_r3_12_eq : ∀ k : Fin 16, trans20Expr 3 12 k = trans20_r3_12 k := by decide +kernel
lemma trans20_r3_13_eq : ∀ k : Fin 16, trans20Expr 3 13 k = trans20_r3_13 k := by decide +kernel
lemma trans20_r3_14_eq : ∀ k : Fin 16, trans20Expr 3 14 k = trans20_r3_14 k := by decide +kernel
lemma trans20_r3_15_eq : ∀ k : Fin 16, trans20Expr 3 15 k = trans20_r3_15 k := by decide +kernel
lemma trans20_r3_eq (i k : Fin 16) : trans20Expr 3 i k = trans20_r3 i k := by
  fin_cases i
  · exact trans20_r3_0_eq k
  · exact trans20_r3_1_eq k
  · exact trans20_r3_2_eq k
  · exact trans20_r3_3_eq k
  · exact trans20_r3_4_eq k
  · exact trans20_r3_5_eq k
  · exact trans20_r3_6_eq k
  · exact trans20_r3_7_eq k
  · exact trans20_r3_8_eq k
  · exact trans20_r3_9_eq k
  · exact trans20_r3_10_eq k
  · exact trans20_r3_11_eq k
  · exact trans20_r3_12_eq k
  · exact trans20_r3_13_eq k
  · exact trans20_r3_14_eq k
  · exact trans20_r3_15_eq k
lemma trans20_r4_0_eq : ∀ k : Fin 16, trans20Expr 4 0 k = trans20_r4_0 k := by decide +kernel
lemma trans20_r4_1_eq : ∀ k : Fin 16, trans20Expr 4 1 k = trans20_r4_1 k := by decide +kernel
lemma trans20_r4_2_eq : ∀ k : Fin 16, trans20Expr 4 2 k = trans20_r4_2 k := by decide +kernel
lemma trans20_r4_3_eq : ∀ k : Fin 16, trans20Expr 4 3 k = trans20_r4_3 k := by decide +kernel
lemma trans20_r4_4_eq : ∀ k : Fin 16, trans20Expr 4 4 k = trans20_r4_4 k := by decide +kernel
lemma trans20_r4_5_eq : ∀ k : Fin 16, trans20Expr 4 5 k = trans20_r4_5 k := by decide +kernel
lemma trans20_r4_6_eq : ∀ k : Fin 16, trans20Expr 4 6 k = trans20_r4_6 k := by decide +kernel
lemma trans20_r4_7_eq : ∀ k : Fin 16, trans20Expr 4 7 k = trans20_r4_7 k := by decide +kernel
lemma trans20_r4_8_eq : ∀ k : Fin 16, trans20Expr 4 8 k = trans20_r4_8 k := by decide +kernel
lemma trans20_r4_9_eq : ∀ k : Fin 16, trans20Expr 4 9 k = trans20_r4_9 k := by decide +kernel
lemma trans20_r4_10_eq : ∀ k : Fin 16, trans20Expr 4 10 k = trans20_r4_10 k := by decide +kernel
lemma trans20_r4_11_eq : ∀ k : Fin 16, trans20Expr 4 11 k = trans20_r4_11 k := by decide +kernel
lemma trans20_r4_12_eq : ∀ k : Fin 16, trans20Expr 4 12 k = trans20_r4_12 k := by decide +kernel
lemma trans20_r4_13_eq : ∀ k : Fin 16, trans20Expr 4 13 k = trans20_r4_13 k := by decide +kernel
lemma trans20_r4_14_eq : ∀ k : Fin 16, trans20Expr 4 14 k = trans20_r4_14 k := by decide +kernel
lemma trans20_r4_15_eq : ∀ k : Fin 16, trans20Expr 4 15 k = trans20_r4_15 k := by decide +kernel
lemma trans20_r4_eq (i k : Fin 16) : trans20Expr 4 i k = trans20_r4 i k := by
  fin_cases i
  · exact trans20_r4_0_eq k
  · exact trans20_r4_1_eq k
  · exact trans20_r4_2_eq k
  · exact trans20_r4_3_eq k
  · exact trans20_r4_4_eq k
  · exact trans20_r4_5_eq k
  · exact trans20_r4_6_eq k
  · exact trans20_r4_7_eq k
  · exact trans20_r4_8_eq k
  · exact trans20_r4_9_eq k
  · exact trans20_r4_10_eq k
  · exact trans20_r4_11_eq k
  · exact trans20_r4_12_eq k
  · exact trans20_r4_13_eq k
  · exact trans20_r4_14_eq k
  · exact trans20_r4_15_eq k
lemma trans20_r5_0_eq : ∀ k : Fin 16, trans20Expr 5 0 k = trans20_r5_0 k := by decide +kernel
lemma trans20_r5_1_eq : ∀ k : Fin 16, trans20Expr 5 1 k = trans20_r5_1 k := by decide +kernel
lemma trans20_r5_2_eq : ∀ k : Fin 16, trans20Expr 5 2 k = trans20_r5_2 k := by decide +kernel
lemma trans20_r5_3_eq : ∀ k : Fin 16, trans20Expr 5 3 k = trans20_r5_3 k := by decide +kernel
lemma trans20_r5_4_eq : ∀ k : Fin 16, trans20Expr 5 4 k = trans20_r5_4 k := by decide +kernel
lemma trans20_r5_5_eq : ∀ k : Fin 16, trans20Expr 5 5 k = trans20_r5_5 k := by decide +kernel
lemma trans20_r5_6_eq : ∀ k : Fin 16, trans20Expr 5 6 k = trans20_r5_6 k := by decide +kernel
lemma trans20_r5_7_eq : ∀ k : Fin 16, trans20Expr 5 7 k = trans20_r5_7 k := by decide +kernel
lemma trans20_r5_8_eq : ∀ k : Fin 16, trans20Expr 5 8 k = trans20_r5_8 k := by decide +kernel
lemma trans20_r5_9_eq : ∀ k : Fin 16, trans20Expr 5 9 k = trans20_r5_9 k := by decide +kernel
lemma trans20_r5_10_eq : ∀ k : Fin 16, trans20Expr 5 10 k = trans20_r5_10 k := by decide +kernel
lemma trans20_r5_11_eq : ∀ k : Fin 16, trans20Expr 5 11 k = trans20_r5_11 k := by decide +kernel
lemma trans20_r5_12_eq : ∀ k : Fin 16, trans20Expr 5 12 k = trans20_r5_12 k := by decide +kernel
lemma trans20_r5_13_eq : ∀ k : Fin 16, trans20Expr 5 13 k = trans20_r5_13 k := by decide +kernel
lemma trans20_r5_14_eq : ∀ k : Fin 16, trans20Expr 5 14 k = trans20_r5_14 k := by decide +kernel
lemma trans20_r5_15_eq : ∀ k : Fin 16, trans20Expr 5 15 k = trans20_r5_15 k := by decide +kernel
lemma trans20_r5_eq (i k : Fin 16) : trans20Expr 5 i k = trans20_r5 i k := by
  fin_cases i
  · exact trans20_r5_0_eq k
  · exact trans20_r5_1_eq k
  · exact trans20_r5_2_eq k
  · exact trans20_r5_3_eq k
  · exact trans20_r5_4_eq k
  · exact trans20_r5_5_eq k
  · exact trans20_r5_6_eq k
  · exact trans20_r5_7_eq k
  · exact trans20_r5_8_eq k
  · exact trans20_r5_9_eq k
  · exact trans20_r5_10_eq k
  · exact trans20_r5_11_eq k
  · exact trans20_r5_12_eq k
  · exact trans20_r5_13_eq k
  · exact trans20_r5_14_eq k
  · exact trans20_r5_15_eq k
lemma trans20_eq (j : Fin 6) (i k : Fin 16) : trans20Expr j i k = trans20 j i k := by
  fin_cases j
  · exact trans20_r0_eq i k
  · exact trans20_r1_eq i k
  · exact trans20_r2_eq i k
  · exact trans20_r3_eq i k
  · exact trans20_r4_eq i k
  · exact trans20_r5_eq i k
lemma trans20_contains (j : Fin 6) (i k : Fin 16) :
    (trans20 j i k).Contains (Complex.exp (Complex.I*Real.pi*z (quadraturePoint j.val (16*i.val+k.val))*(20:ℕ))) := by
  rw [← trans20_eq]
  unfold trans20Expr
  convert exp_transformed_step (trans19_contains j i k) (transStep_contains_g j i k) using 1 <;> first | (with_reducible_and_instances rfl) | (norm_num)
end SharpPlanar.CachedData

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_TransformedPowers30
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
open IntegerIntervals IntegerBasis IntegerGrid IntegerAlpha IntegerCompact
lemma trans21_r0_0_eq : ∀ k : Fin 16, trans21Expr 0 0 k = trans21_r0_0 k := by decide +kernel
lemma trans21_r0_1_eq : ∀ k : Fin 16, trans21Expr 0 1 k = trans21_r0_1 k := by decide +kernel
lemma trans21_r0_2_eq : ∀ k : Fin 16, trans21Expr 0 2 k = trans21_r0_2 k := by decide +kernel
lemma trans21_r0_3_eq : ∀ k : Fin 16, trans21Expr 0 3 k = trans21_r0_3 k := by decide +kernel
lemma trans21_r0_4_eq : ∀ k : Fin 16, trans21Expr 0 4 k = trans21_r0_4 k := by decide +kernel
lemma trans21_r0_5_eq : ∀ k : Fin 16, trans21Expr 0 5 k = trans21_r0_5 k := by decide +kernel
lemma trans21_r0_6_eq : ∀ k : Fin 16, trans21Expr 0 6 k = trans21_r0_6 k := by decide +kernel
lemma trans21_r0_7_eq : ∀ k : Fin 16, trans21Expr 0 7 k = trans21_r0_7 k := by decide +kernel
lemma trans21_r0_8_eq : ∀ k : Fin 16, trans21Expr 0 8 k = trans21_r0_8 k := by decide +kernel
lemma trans21_r0_9_eq : ∀ k : Fin 16, trans21Expr 0 9 k = trans21_r0_9 k := by decide +kernel
lemma trans21_r0_10_eq : ∀ k : Fin 16, trans21Expr 0 10 k = trans21_r0_10 k := by decide +kernel
lemma trans21_r0_11_eq : ∀ k : Fin 16, trans21Expr 0 11 k = trans21_r0_11 k := by decide +kernel
lemma trans21_r0_12_eq : ∀ k : Fin 16, trans21Expr 0 12 k = trans21_r0_12 k := by decide +kernel
lemma trans21_r0_13_eq : ∀ k : Fin 16, trans21Expr 0 13 k = trans21_r0_13 k := by decide +kernel
lemma trans21_r0_14_eq : ∀ k : Fin 16, trans21Expr 0 14 k = trans21_r0_14 k := by decide +kernel
lemma trans21_r0_15_eq : ∀ k : Fin 16, trans21Expr 0 15 k = trans21_r0_15 k := by decide +kernel
lemma trans21_r0_eq (i k : Fin 16) : trans21Expr 0 i k = trans21_r0 i k := by
  fin_cases i
  · exact trans21_r0_0_eq k
  · exact trans21_r0_1_eq k
  · exact trans21_r0_2_eq k
  · exact trans21_r0_3_eq k
  · exact trans21_r0_4_eq k
  · exact trans21_r0_5_eq k
  · exact trans21_r0_6_eq k
  · exact trans21_r0_7_eq k
  · exact trans21_r0_8_eq k
  · exact trans21_r0_9_eq k
  · exact trans21_r0_10_eq k
  · exact trans21_r0_11_eq k
  · exact trans21_r0_12_eq k
  · exact trans21_r0_13_eq k
  · exact trans21_r0_14_eq k
  · exact trans21_r0_15_eq k
lemma trans21_r1_0_eq : ∀ k : Fin 16, trans21Expr 1 0 k = trans21_r1_0 k := by decide +kernel
lemma trans21_r1_1_eq : ∀ k : Fin 16, trans21Expr 1 1 k = trans21_r1_1 k := by decide +kernel
lemma trans21_r1_2_eq : ∀ k : Fin 16, trans21Expr 1 2 k = trans21_r1_2 k := by decide +kernel
lemma trans21_r1_3_eq : ∀ k : Fin 16, trans21Expr 1 3 k = trans21_r1_3 k := by decide +kernel
lemma trans21_r1_4_eq : ∀ k : Fin 16, trans21Expr 1 4 k = trans21_r1_4 k := by decide +kernel
lemma trans21_r1_5_eq : ∀ k : Fin 16, trans21Expr 1 5 k = trans21_r1_5 k := by decide +kernel
lemma trans21_r1_6_eq : ∀ k : Fin 16, trans21Expr 1 6 k = trans21_r1_6 k := by decide +kernel
lemma trans21_r1_7_eq : ∀ k : Fin 16, trans21Expr 1 7 k = trans21_r1_7 k := by decide +kernel
lemma trans21_r1_8_eq : ∀ k : Fin 16, trans21Expr 1 8 k = trans21_r1_8 k := by decide +kernel
lemma trans21_r1_9_eq : ∀ k : Fin 16, trans21Expr 1 9 k = trans21_r1_9 k := by decide +kernel
lemma trans21_r1_10_eq : ∀ k : Fin 16, trans21Expr 1 10 k = trans21_r1_10 k := by decide +kernel
lemma trans21_r1_11_eq : ∀ k : Fin 16, trans21Expr 1 11 k = trans21_r1_11 k := by decide +kernel
lemma trans21_r1_12_eq : ∀ k : Fin 16, trans21Expr 1 12 k = trans21_r1_12 k := by decide +kernel
lemma trans21_r1_13_eq : ∀ k : Fin 16, trans21Expr 1 13 k = trans21_r1_13 k := by decide +kernel
lemma trans21_r1_14_eq : ∀ k : Fin 16, trans21Expr 1 14 k = trans21_r1_14 k := by decide +kernel
lemma trans21_r1_15_eq : ∀ k : Fin 16, trans21Expr 1 15 k = trans21_r1_15 k := by decide +kernel
lemma trans21_r1_eq (i k : Fin 16) : trans21Expr 1 i k = trans21_r1 i k := by
  fin_cases i
  · exact trans21_r1_0_eq k
  · exact trans21_r1_1_eq k
  · exact trans21_r1_2_eq k
  · exact trans21_r1_3_eq k
  · exact trans21_r1_4_eq k
  · exact trans21_r1_5_eq k
  · exact trans21_r1_6_eq k
  · exact trans21_r1_7_eq k
  · exact trans21_r1_8_eq k
  · exact trans21_r1_9_eq k
  · exact trans21_r1_10_eq k
  · exact trans21_r1_11_eq k
  · exact trans21_r1_12_eq k
  · exact trans21_r1_13_eq k
  · exact trans21_r1_14_eq k
  · exact trans21_r1_15_eq k
lemma trans21_r2_0_eq : ∀ k : Fin 16, trans21Expr 2 0 k = trans21_r2_0 k := by decide +kernel
lemma trans21_r2_1_eq : ∀ k : Fin 16, trans21Expr 2 1 k = trans21_r2_1 k := by decide +kernel
lemma trans21_r2_2_eq : ∀ k : Fin 16, trans21Expr 2 2 k = trans21_r2_2 k := by decide +kernel
lemma trans21_r2_3_eq : ∀ k : Fin 16, trans21Expr 2 3 k = trans21_r2_3 k := by decide +kernel
lemma trans21_r2_4_eq : ∀ k : Fin 16, trans21Expr 2 4 k = trans21_r2_4 k := by decide +kernel
lemma trans21_r2_5_eq : ∀ k : Fin 16, trans21Expr 2 5 k = trans21_r2_5 k := by decide +kernel
lemma trans21_r2_6_eq : ∀ k : Fin 16, trans21Expr 2 6 k = trans21_r2_6 k := by decide +kernel
lemma trans21_r2_7_eq : ∀ k : Fin 16, trans21Expr 2 7 k = trans21_r2_7 k := by decide +kernel
lemma trans21_r2_8_eq : ∀ k : Fin 16, trans21Expr 2 8 k = trans21_r2_8 k := by decide +kernel
lemma trans21_r2_9_eq : ∀ k : Fin 16, trans21Expr 2 9 k = trans21_r2_9 k := by decide +kernel
lemma trans21_r2_10_eq : ∀ k : Fin 16, trans21Expr 2 10 k = trans21_r2_10 k := by decide +kernel
lemma trans21_r2_11_eq : ∀ k : Fin 16, trans21Expr 2 11 k = trans21_r2_11 k := by decide +kernel
lemma trans21_r2_12_eq : ∀ k : Fin 16, trans21Expr 2 12 k = trans21_r2_12 k := by decide +kernel
lemma trans21_r2_13_eq : ∀ k : Fin 16, trans21Expr 2 13 k = trans21_r2_13 k := by decide +kernel
lemma trans21_r2_14_eq : ∀ k : Fin 16, trans21Expr 2 14 k = trans21_r2_14 k := by decide +kernel
lemma trans21_r2_15_eq : ∀ k : Fin 16, trans21Expr 2 15 k = trans21_r2_15 k := by decide +kernel
lemma trans21_r2_eq (i k : Fin 16) : trans21Expr 2 i k = trans21_r2 i k := by
  fin_cases i
  · exact trans21_r2_0_eq k
  · exact trans21_r2_1_eq k
  · exact trans21_r2_2_eq k
  · exact trans21_r2_3_eq k
  · exact trans21_r2_4_eq k
  · exact trans21_r2_5_eq k
  · exact trans21_r2_6_eq k
  · exact trans21_r2_7_eq k
  · exact trans21_r2_8_eq k
  · exact trans21_r2_9_eq k
  · exact trans21_r2_10_eq k
  · exact trans21_r2_11_eq k
  · exact trans21_r2_12_eq k
  · exact trans21_r2_13_eq k
  · exact trans21_r2_14_eq k
  · exact trans21_r2_15_eq k
lemma trans21_r3_0_eq : ∀ k : Fin 16, trans21Expr 3 0 k = trans21_r3_0 k := by decide +kernel
lemma trans21_r3_1_eq : ∀ k : Fin 16, trans21Expr 3 1 k = trans21_r3_1 k := by decide +kernel
lemma trans21_r3_2_eq : ∀ k : Fin 16, trans21Expr 3 2 k = trans21_r3_2 k := by decide +kernel
lemma trans21_r3_3_eq : ∀ k : Fin 16, trans21Expr 3 3 k = trans21_r3_3 k := by decide +kernel
lemma trans21_r3_4_eq : ∀ k : Fin 16, trans21Expr 3 4 k = trans21_r3_4 k := by decide +kernel
lemma trans21_r3_5_eq : ∀ k : Fin 16, trans21Expr 3 5 k = trans21_r3_5 k := by decide +kernel
lemma trans21_r3_6_eq : ∀ k : Fin 16, trans21Expr 3 6 k = trans21_r3_6 k := by decide +kernel
lemma trans21_r3_7_eq : ∀ k : Fin 16, trans21Expr 3 7 k = trans21_r3_7 k := by decide +kernel
lemma trans21_r3_8_eq : ∀ k : Fin 16, trans21Expr 3 8 k = trans21_r3_8 k := by decide +kernel
lemma trans21_r3_9_eq : ∀ k : Fin 16, trans21Expr 3 9 k = trans21_r3_9 k := by decide +kernel
lemma trans21_r3_10_eq : ∀ k : Fin 16, trans21Expr 3 10 k = trans21_r3_10 k := by decide +kernel
lemma trans21_r3_11_eq : ∀ k : Fin 16, trans21Expr 3 11 k = trans21_r3_11 k := by decide +kernel
lemma trans21_r3_12_eq : ∀ k : Fin 16, trans21Expr 3 12 k = trans21_r3_12 k := by decide +kernel
lemma trans21_r3_13_eq : ∀ k : Fin 16, trans21Expr 3 13 k = trans21_r3_13 k := by decide +kernel
lemma trans21_r3_14_eq : ∀ k : Fin 16, trans21Expr 3 14 k = trans21_r3_14 k := by decide +kernel
lemma trans21_r3_15_eq : ∀ k : Fin 16, trans21Expr 3 15 k = trans21_r3_15 k := by decide +kernel
lemma trans21_r3_eq (i k : Fin 16) : trans21Expr 3 i k = trans21_r3 i k := by
  fin_cases i
  · exact trans21_r3_0_eq k
  · exact trans21_r3_1_eq k
  · exact trans21_r3_2_eq k
  · exact trans21_r3_3_eq k
  · exact trans21_r3_4_eq k
  · exact trans21_r3_5_eq k
  · exact trans21_r3_6_eq k
  · exact trans21_r3_7_eq k
  · exact trans21_r3_8_eq k
  · exact trans21_r3_9_eq k
  · exact trans21_r3_10_eq k
  · exact trans21_r3_11_eq k
  · exact trans21_r3_12_eq k
  · exact trans21_r3_13_eq k
  · exact trans21_r3_14_eq k
  · exact trans21_r3_15_eq k
lemma trans21_r4_0_eq : ∀ k : Fin 16, trans21Expr 4 0 k = trans21_r4_0 k := by decide +kernel
lemma trans21_r4_1_eq : ∀ k : Fin 16, trans21Expr 4 1 k = trans21_r4_1 k := by decide +kernel
lemma trans21_r4_2_eq : ∀ k : Fin 16, trans21Expr 4 2 k = trans21_r4_2 k := by decide +kernel
lemma trans21_r4_3_eq : ∀ k : Fin 16, trans21Expr 4 3 k = trans21_r4_3 k := by decide +kernel
lemma trans21_r4_4_eq : ∀ k : Fin 16, trans21Expr 4 4 k = trans21_r4_4 k := by decide +kernel
lemma trans21_r4_5_eq : ∀ k : Fin 16, trans21Expr 4 5 k = trans21_r4_5 k := by decide +kernel
lemma trans21_r4_6_eq : ∀ k : Fin 16, trans21Expr 4 6 k = trans21_r4_6 k := by decide +kernel
lemma trans21_r4_7_eq : ∀ k : Fin 16, trans21Expr 4 7 k = trans21_r4_7 k := by decide +kernel
lemma trans21_r4_8_eq : ∀ k : Fin 16, trans21Expr 4 8 k = trans21_r4_8 k := by decide +kernel
lemma trans21_r4_9_eq : ∀ k : Fin 16, trans21Expr 4 9 k = trans21_r4_9 k := by decide +kernel
lemma trans21_r4_10_eq : ∀ k : Fin 16, trans21Expr 4 10 k = trans21_r4_10 k := by decide +kernel
lemma trans21_r4_11_eq : ∀ k : Fin 16, trans21Expr 4 11 k = trans21_r4_11 k := by decide +kernel
lemma trans21_r4_12_eq : ∀ k : Fin 16, trans21Expr 4 12 k = trans21_r4_12 k := by decide +kernel
lemma trans21_r4_13_eq : ∀ k : Fin 16, trans21Expr 4 13 k = trans21_r4_13 k := by decide +kernel
lemma trans21_r4_14_eq : ∀ k : Fin 16, trans21Expr 4 14 k = trans21_r4_14 k := by decide +kernel
lemma trans21_r4_15_eq : ∀ k : Fin 16, trans21Expr 4 15 k = trans21_r4_15 k := by decide +kernel
lemma trans21_r4_eq (i k : Fin 16) : trans21Expr 4 i k = trans21_r4 i k := by
  fin_cases i
  · exact trans21_r4_0_eq k
  · exact trans21_r4_1_eq k
  · exact trans21_r4_2_eq k
  · exact trans21_r4_3_eq k
  · exact trans21_r4_4_eq k
  · exact trans21_r4_5_eq k
  · exact trans21_r4_6_eq k
  · exact trans21_r4_7_eq k
  · exact trans21_r4_8_eq k
  · exact trans21_r4_9_eq k
  · exact trans21_r4_10_eq k
  · exact trans21_r4_11_eq k
  · exact trans21_r4_12_eq k
  · exact trans21_r4_13_eq k
  · exact trans21_r4_14_eq k
  · exact trans21_r4_15_eq k
lemma trans21_r5_0_eq : ∀ k : Fin 16, trans21Expr 5 0 k = trans21_r5_0 k := by decide +kernel
lemma trans21_r5_1_eq : ∀ k : Fin 16, trans21Expr 5 1 k = trans21_r5_1 k := by decide +kernel
lemma trans21_r5_2_eq : ∀ k : Fin 16, trans21Expr 5 2 k = trans21_r5_2 k := by decide +kernel
lemma trans21_r5_3_eq : ∀ k : Fin 16, trans21Expr 5 3 k = trans21_r5_3 k := by decide +kernel
lemma trans21_r5_4_eq : ∀ k : Fin 16, trans21Expr 5 4 k = trans21_r5_4 k := by decide +kernel
lemma trans21_r5_5_eq : ∀ k : Fin 16, trans21Expr 5 5 k = trans21_r5_5 k := by decide +kernel
lemma trans21_r5_6_eq : ∀ k : Fin 16, trans21Expr 5 6 k = trans21_r5_6 k := by decide +kernel
lemma trans21_r5_7_eq : ∀ k : Fin 16, trans21Expr 5 7 k = trans21_r5_7 k := by decide +kernel
lemma trans21_r5_8_eq : ∀ k : Fin 16, trans21Expr 5 8 k = trans21_r5_8 k := by decide +kernel
lemma trans21_r5_9_eq : ∀ k : Fin 16, trans21Expr 5 9 k = trans21_r5_9 k := by decide +kernel
lemma trans21_r5_10_eq : ∀ k : Fin 16, trans21Expr 5 10 k = trans21_r5_10 k := by decide +kernel
lemma trans21_r5_11_eq : ∀ k : Fin 16, trans21Expr 5 11 k = trans21_r5_11 k := by decide +kernel
lemma trans21_r5_12_eq : ∀ k : Fin 16, trans21Expr 5 12 k = trans21_r5_12 k := by decide +kernel
lemma trans21_r5_13_eq : ∀ k : Fin 16, trans21Expr 5 13 k = trans21_r5_13 k := by decide +kernel
lemma trans21_r5_14_eq : ∀ k : Fin 16, trans21Expr 5 14 k = trans21_r5_14 k := by decide +kernel
lemma trans21_r5_15_eq : ∀ k : Fin 16, trans21Expr 5 15 k = trans21_r5_15 k := by decide +kernel
lemma trans21_r5_eq (i k : Fin 16) : trans21Expr 5 i k = trans21_r5 i k := by
  fin_cases i
  · exact trans21_r5_0_eq k
  · exact trans21_r5_1_eq k
  · exact trans21_r5_2_eq k
  · exact trans21_r5_3_eq k
  · exact trans21_r5_4_eq k
  · exact trans21_r5_5_eq k
  · exact trans21_r5_6_eq k
  · exact trans21_r5_7_eq k
  · exact trans21_r5_8_eq k
  · exact trans21_r5_9_eq k
  · exact trans21_r5_10_eq k
  · exact trans21_r5_11_eq k
  · exact trans21_r5_12_eq k
  · exact trans21_r5_13_eq k
  · exact trans21_r5_14_eq k
  · exact trans21_r5_15_eq k
lemma trans21_eq (j : Fin 6) (i k : Fin 16) : trans21Expr j i k = trans21 j i k := by
  fin_cases j
  · exact trans21_r0_eq i k
  · exact trans21_r1_eq i k
  · exact trans21_r2_eq i k
  · exact trans21_r3_eq i k
  · exact trans21_r4_eq i k
  · exact trans21_r5_eq i k
lemma trans21_contains (j : Fin 6) (i k : Fin 16) :
    (trans21 j i k).Contains (Complex.exp (Complex.I*Real.pi*z (quadraturePoint j.val (16*i.val+k.val))*(21:ℕ))) := by
  rw [← trans21_eq]
  unfold trans21Expr
  convert exp_transformed_step (trans20_contains j i k) (transStep_contains_g j i k) using 1 <;> first | (with_reducible_and_instances rfl) | (norm_num)
end SharpPlanar.CachedData

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_KernelValues30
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
open IntegerIntervals IntegerBasis IntegerGrid IntegerAlpha IntegerCompact
lemma kernel21_0_r0_0_eq : ∀ k : Fin 16, kernel21_0Expr 0 0 k = kernel21_0_r0_0 k := by decide +kernel
lemma kernel21_0_r0_1_eq : ∀ k : Fin 16, kernel21_0Expr 0 1 k = kernel21_0_r0_1 k := by decide +kernel
lemma kernel21_0_r0_2_eq : ∀ k : Fin 16, kernel21_0Expr 0 2 k = kernel21_0_r0_2 k := by decide +kernel
lemma kernel21_0_r0_3_eq : ∀ k : Fin 16, kernel21_0Expr 0 3 k = kernel21_0_r0_3 k := by decide +kernel
lemma kernel21_0_r0_4_eq : ∀ k : Fin 16, kernel21_0Expr 0 4 k = kernel21_0_r0_4 k := by decide +kernel
lemma kernel21_0_r0_5_eq : ∀ k : Fin 16, kernel21_0Expr 0 5 k = kernel21_0_r0_5 k := by decide +kernel
lemma kernel21_0_r0_6_eq : ∀ k : Fin 16, kernel21_0Expr 0 6 k = kernel21_0_r0_6 k := by decide +kernel
lemma kernel21_0_r0_7_eq : ∀ k : Fin 16, kernel21_0Expr 0 7 k = kernel21_0_r0_7 k := by decide +kernel
lemma kernel21_0_r0_8_eq : ∀ k : Fin 16, kernel21_0Expr 0 8 k = kernel21_0_r0_8 k := by decide +kernel
lemma kernel21_0_r0_9_eq : ∀ k : Fin 16, kernel21_0Expr 0 9 k = kernel21_0_r0_9 k := by decide +kernel
lemma kernel21_0_r0_10_eq : ∀ k : Fin 16, kernel21_0Expr 0 10 k = kernel21_0_r0_10 k := by decide +kernel
lemma kernel21_0_r0_11_eq : ∀ k : Fin 16, kernel21_0Expr 0 11 k = kernel21_0_r0_11 k := by decide +kernel
lemma kernel21_0_r0_12_eq : ∀ k : Fin 16, kernel21_0Expr 0 12 k = kernel21_0_r0_12 k := by decide +kernel
lemma kernel21_0_r0_13_eq : ∀ k : Fin 16, kernel21_0Expr 0 13 k = kernel21_0_r0_13 k := by decide +kernel
lemma kernel21_0_r0_14_eq : ∀ k : Fin 16, kernel21_0Expr 0 14 k = kernel21_0_r0_14 k := by decide +kernel
lemma kernel21_0_r0_15_eq : ∀ k : Fin 16, kernel21_0Expr 0 15 k = kernel21_0_r0_15 k := by decide +kernel
lemma kernel21_0_r0_eq (i k : Fin 16) : kernel21_0Expr 0 i k = kernel21_0_r0 i k := by
  fin_cases i
  · exact kernel21_0_r0_0_eq k
  · exact kernel21_0_r0_1_eq k
  · exact kernel21_0_r0_2_eq k
  · exact kernel21_0_r0_3_eq k
  · exact kernel21_0_r0_4_eq k
  · exact kernel21_0_r0_5_eq k
  · exact kernel21_0_r0_6_eq k
  · exact kernel21_0_r0_7_eq k
  · exact kernel21_0_r0_8_eq k
  · exact kernel21_0_r0_9_eq k
  · exact kernel21_0_r0_10_eq k
  · exact kernel21_0_r0_11_eq k
  · exact kernel21_0_r0_12_eq k
  · exact kernel21_0_r0_13_eq k
  · exact kernel21_0_r0_14_eq k
  · exact kernel21_0_r0_15_eq k
lemma kernel21_0_r1_0_eq : ∀ k : Fin 16, kernel21_0Expr 1 0 k = kernel21_0_r1_0 k := by decide +kernel
lemma kernel21_0_r1_1_eq : ∀ k : Fin 16, kernel21_0Expr 1 1 k = kernel21_0_r1_1 k := by decide +kernel
lemma kernel21_0_r1_2_eq : ∀ k : Fin 16, kernel21_0Expr 1 2 k = kernel21_0_r1_2 k := by decide +kernel
lemma kernel21_0_r1_3_eq : ∀ k : Fin 16, kernel21_0Expr 1 3 k = kernel21_0_r1_3 k := by decide +kernel
lemma kernel21_0_r1_4_eq : ∀ k : Fin 16, kernel21_0Expr 1 4 k = kernel21_0_r1_4 k := by decide +kernel
lemma kernel21_0_r1_5_eq : ∀ k : Fin 16, kernel21_0Expr 1 5 k = kernel21_0_r1_5 k := by decide +kernel
lemma kernel21_0_r1_6_eq : ∀ k : Fin 16, kernel21_0Expr 1 6 k = kernel21_0_r1_6 k := by decide +kernel
lemma kernel21_0_r1_7_eq : ∀ k : Fin 16, kernel21_0Expr 1 7 k = kernel21_0_r1_7 k := by decide +kernel
lemma kernel21_0_r1_8_eq : ∀ k : Fin 16, kernel21_0Expr 1 8 k = kernel21_0_r1_8 k := by decide +kernel
lemma kernel21_0_r1_9_eq : ∀ k : Fin 16, kernel21_0Expr 1 9 k = kernel21_0_r1_9 k := by decide +kernel
lemma kernel21_0_r1_10_eq : ∀ k : Fin 16, kernel21_0Expr 1 10 k = kernel21_0_r1_10 k := by decide +kernel
lemma kernel21_0_r1_11_eq : ∀ k : Fin 16, kernel21_0Expr 1 11 k = kernel21_0_r1_11 k := by decide +kernel
lemma kernel21_0_r1_12_eq : ∀ k : Fin 16, kernel21_0Expr 1 12 k = kernel21_0_r1_12 k := by decide +kernel
lemma kernel21_0_r1_13_eq : ∀ k : Fin 16, kernel21_0Expr 1 13 k = kernel21_0_r1_13 k := by decide +kernel
lemma kernel21_0_r1_14_eq : ∀ k : Fin 16, kernel21_0Expr 1 14 k = kernel21_0_r1_14 k := by decide +kernel
lemma kernel21_0_r1_15_eq : ∀ k : Fin 16, kernel21_0Expr 1 15 k = kernel21_0_r1_15 k := by decide +kernel
lemma kernel21_0_r1_eq (i k : Fin 16) : kernel21_0Expr 1 i k = kernel21_0_r1 i k := by
  fin_cases i
  · exact kernel21_0_r1_0_eq k
  · exact kernel21_0_r1_1_eq k
  · exact kernel21_0_r1_2_eq k
  · exact kernel21_0_r1_3_eq k
  · exact kernel21_0_r1_4_eq k
  · exact kernel21_0_r1_5_eq k
  · exact kernel21_0_r1_6_eq k
  · exact kernel21_0_r1_7_eq k
  · exact kernel21_0_r1_8_eq k
  · exact kernel21_0_r1_9_eq k
  · exact kernel21_0_r1_10_eq k
  · exact kernel21_0_r1_11_eq k
  · exact kernel21_0_r1_12_eq k
  · exact kernel21_0_r1_13_eq k
  · exact kernel21_0_r1_14_eq k
  · exact kernel21_0_r1_15_eq k
lemma kernel21_0_r2_0_eq : ∀ k : Fin 16, kernel21_0Expr 2 0 k = kernel21_0_r2_0 k := by decide +kernel
lemma kernel21_0_r2_1_eq : ∀ k : Fin 16, kernel21_0Expr 2 1 k = kernel21_0_r2_1 k := by decide +kernel
lemma kernel21_0_r2_2_eq : ∀ k : Fin 16, kernel21_0Expr 2 2 k = kernel21_0_r2_2 k := by decide +kernel
lemma kernel21_0_r2_3_eq : ∀ k : Fin 16, kernel21_0Expr 2 3 k = kernel21_0_r2_3 k := by decide +kernel
lemma kernel21_0_r2_4_eq : ∀ k : Fin 16, kernel21_0Expr 2 4 k = kernel21_0_r2_4 k := by decide +kernel
lemma kernel21_0_r2_5_eq : ∀ k : Fin 16, kernel21_0Expr 2 5 k = kernel21_0_r2_5 k := by decide +kernel
lemma kernel21_0_r2_6_eq : ∀ k : Fin 16, kernel21_0Expr 2 6 k = kernel21_0_r2_6 k := by decide +kernel
lemma kernel21_0_r2_7_eq : ∀ k : Fin 16, kernel21_0Expr 2 7 k = kernel21_0_r2_7 k := by decide +kernel
lemma kernel21_0_r2_8_eq : ∀ k : Fin 16, kernel21_0Expr 2 8 k = kernel21_0_r2_8 k := by decide +kernel
lemma kernel21_0_r2_9_eq : ∀ k : Fin 16, kernel21_0Expr 2 9 k = kernel21_0_r2_9 k := by decide +kernel
lemma kernel21_0_r2_10_eq : ∀ k : Fin 16, kernel21_0Expr 2 10 k = kernel21_0_r2_10 k := by decide +kernel
lemma kernel21_0_r2_11_eq : ∀ k : Fin 16, kernel21_0Expr 2 11 k = kernel21_0_r2_11 k := by decide +kernel
lemma kernel21_0_r2_12_eq : ∀ k : Fin 16, kernel21_0Expr 2 12 k = kernel21_0_r2_12 k := by decide +kernel
lemma kernel21_0_r2_13_eq : ∀ k : Fin 16, kernel21_0Expr 2 13 k = kernel21_0_r2_13 k := by decide +kernel
lemma kernel21_0_r2_14_eq : ∀ k : Fin 16, kernel21_0Expr 2 14 k = kernel21_0_r2_14 k := by decide +kernel
lemma kernel21_0_r2_15_eq : ∀ k : Fin 16, kernel21_0Expr 2 15 k = kernel21_0_r2_15 k := by decide +kernel
lemma kernel21_0_r2_eq (i k : Fin 16) : kernel21_0Expr 2 i k = kernel21_0_r2 i k := by
  fin_cases i
  · exact kernel21_0_r2_0_eq k
  · exact kernel21_0_r2_1_eq k
  · exact kernel21_0_r2_2_eq k
  · exact kernel21_0_r2_3_eq k
  · exact kernel21_0_r2_4_eq k
  · exact kernel21_0_r2_5_eq k
  · exact kernel21_0_r2_6_eq k
  · exact kernel21_0_r2_7_eq k
  · exact kernel21_0_r2_8_eq k
  · exact kernel21_0_r2_9_eq k
  · exact kernel21_0_r2_10_eq k
  · exact kernel21_0_r2_11_eq k
  · exact kernel21_0_r2_12_eq k
  · exact kernel21_0_r2_13_eq k
  · exact kernel21_0_r2_14_eq k
  · exact kernel21_0_r2_15_eq k
lemma kernel21_0_r3_0_eq : ∀ k : Fin 16, kernel21_0Expr 3 0 k = kernel21_0_r3_0 k := by decide +kernel
lemma kernel21_0_r3_1_eq : ∀ k : Fin 16, kernel21_0Expr 3 1 k = kernel21_0_r3_1 k := by decide +kernel
lemma kernel21_0_r3_2_eq : ∀ k : Fin 16, kernel21_0Expr 3 2 k = kernel21_0_r3_2 k := by decide +kernel
lemma kernel21_0_r3_3_eq : ∀ k : Fin 16, kernel21_0Expr 3 3 k = kernel21_0_r3_3 k := by decide +kernel
lemma kernel21_0_r3_4_eq : ∀ k : Fin 16, kernel21_0Expr 3 4 k = kernel21_0_r3_4 k := by decide +kernel
lemma kernel21_0_r3_5_eq : ∀ k : Fin 16, kernel21_0Expr 3 5 k = kernel21_0_r3_5 k := by decide +kernel
lemma kernel21_0_r3_6_eq : ∀ k : Fin 16, kernel21_0Expr 3 6 k = kernel21_0_r3_6 k := by decide +kernel
lemma kernel21_0_r3_7_eq : ∀ k : Fin 16, kernel21_0Expr 3 7 k = kernel21_0_r3_7 k := by decide +kernel
lemma kernel21_0_r3_8_eq : ∀ k : Fin 16, kernel21_0Expr 3 8 k = kernel21_0_r3_8 k := by decide +kernel
lemma kernel21_0_r3_9_eq : ∀ k : Fin 16, kernel21_0Expr 3 9 k = kernel21_0_r3_9 k := by decide +kernel
lemma kernel21_0_r3_10_eq : ∀ k : Fin 16, kernel21_0Expr 3 10 k = kernel21_0_r3_10 k := by decide +kernel
lemma kernel21_0_r3_11_eq : ∀ k : Fin 16, kernel21_0Expr 3 11 k = kernel21_0_r3_11 k := by decide +kernel
lemma kernel21_0_r3_12_eq : ∀ k : Fin 16, kernel21_0Expr 3 12 k = kernel21_0_r3_12 k := by decide +kernel
lemma kernel21_0_r3_13_eq : ∀ k : Fin 16, kernel21_0Expr 3 13 k = kernel21_0_r3_13 k := by decide +kernel
lemma kernel21_0_r3_14_eq : ∀ k : Fin 16, kernel21_0Expr 3 14 k = kernel21_0_r3_14 k := by decide +kernel
lemma kernel21_0_r3_15_eq : ∀ k : Fin 16, kernel21_0Expr 3 15 k = kernel21_0_r3_15 k := by decide +kernel
lemma kernel21_0_r3_eq (i k : Fin 16) : kernel21_0Expr 3 i k = kernel21_0_r3 i k := by
  fin_cases i
  · exact kernel21_0_r3_0_eq k
  · exact kernel21_0_r3_1_eq k
  · exact kernel21_0_r3_2_eq k
  · exact kernel21_0_r3_3_eq k
  · exact kernel21_0_r3_4_eq k
  · exact kernel21_0_r3_5_eq k
  · exact kernel21_0_r3_6_eq k
  · exact kernel21_0_r3_7_eq k
  · exact kernel21_0_r3_8_eq k
  · exact kernel21_0_r3_9_eq k
  · exact kernel21_0_r3_10_eq k
  · exact kernel21_0_r3_11_eq k
  · exact kernel21_0_r3_12_eq k
  · exact kernel21_0_r3_13_eq k
  · exact kernel21_0_r3_14_eq k
  · exact kernel21_0_r3_15_eq k
lemma kernel21_0_r4_0_eq : ∀ k : Fin 16, kernel21_0Expr 4 0 k = kernel21_0_r4_0 k := by decide +kernel
lemma kernel21_0_r4_1_eq : ∀ k : Fin 16, kernel21_0Expr 4 1 k = kernel21_0_r4_1 k := by decide +kernel
lemma kernel21_0_r4_2_eq : ∀ k : Fin 16, kernel21_0Expr 4 2 k = kernel21_0_r4_2 k := by decide +kernel
lemma kernel21_0_r4_3_eq : ∀ k : Fin 16, kernel21_0Expr 4 3 k = kernel21_0_r4_3 k := by decide +kernel
lemma kernel21_0_r4_4_eq : ∀ k : Fin 16, kernel21_0Expr 4 4 k = kernel21_0_r4_4 k := by decide +kernel
lemma kernel21_0_r4_5_eq : ∀ k : Fin 16, kernel21_0Expr 4 5 k = kernel21_0_r4_5 k := by decide +kernel
lemma kernel21_0_r4_6_eq : ∀ k : Fin 16, kernel21_0Expr 4 6 k = kernel21_0_r4_6 k := by decide +kernel
lemma kernel21_0_r4_7_eq : ∀ k : Fin 16, kernel21_0Expr 4 7 k = kernel21_0_r4_7 k := by decide +kernel
lemma kernel21_0_r4_8_eq : ∀ k : Fin 16, kernel21_0Expr 4 8 k = kernel21_0_r4_8 k := by decide +kernel
lemma kernel21_0_r4_9_eq : ∀ k : Fin 16, kernel21_0Expr 4 9 k = kernel21_0_r4_9 k := by decide +kernel
lemma kernel21_0_r4_10_eq : ∀ k : Fin 16, kernel21_0Expr 4 10 k = kernel21_0_r4_10 k := by decide +kernel
lemma kernel21_0_r4_11_eq : ∀ k : Fin 16, kernel21_0Expr 4 11 k = kernel21_0_r4_11 k := by decide +kernel
lemma kernel21_0_r4_12_eq : ∀ k : Fin 16, kernel21_0Expr 4 12 k = kernel21_0_r4_12 k := by decide +kernel
lemma kernel21_0_r4_13_eq : ∀ k : Fin 16, kernel21_0Expr 4 13 k = kernel21_0_r4_13 k := by decide +kernel
lemma kernel21_0_r4_14_eq : ∀ k : Fin 16, kernel21_0Expr 4 14 k = kernel21_0_r4_14 k := by decide +kernel
lemma kernel21_0_r4_15_eq : ∀ k : Fin 16, kernel21_0Expr 4 15 k = kernel21_0_r4_15 k := by decide +kernel
lemma kernel21_0_r4_eq (i k : Fin 16) : kernel21_0Expr 4 i k = kernel21_0_r4 i k := by
  fin_cases i
  · exact kernel21_0_r4_0_eq k
  · exact kernel21_0_r4_1_eq k
  · exact kernel21_0_r4_2_eq k
  · exact kernel21_0_r4_3_eq k
  · exact kernel21_0_r4_4_eq k
  · exact kernel21_0_r4_5_eq k
  · exact kernel21_0_r4_6_eq k
  · exact kernel21_0_r4_7_eq k
  · exact kernel21_0_r4_8_eq k
  · exact kernel21_0_r4_9_eq k
  · exact kernel21_0_r4_10_eq k
  · exact kernel21_0_r4_11_eq k
  · exact kernel21_0_r4_12_eq k
  · exact kernel21_0_r4_13_eq k
  · exact kernel21_0_r4_14_eq k
  · exact kernel21_0_r4_15_eq k
lemma kernel21_0_r5_0_eq : ∀ k : Fin 16, kernel21_0Expr 5 0 k = kernel21_0_r5_0 k := by decide +kernel
lemma kernel21_0_r5_1_eq : ∀ k : Fin 16, kernel21_0Expr 5 1 k = kernel21_0_r5_1 k := by decide +kernel
lemma kernel21_0_r5_2_eq : ∀ k : Fin 16, kernel21_0Expr 5 2 k = kernel21_0_r5_2 k := by decide +kernel
lemma kernel21_0_r5_3_eq : ∀ k : Fin 16, kernel21_0Expr 5 3 k = kernel21_0_r5_3 k := by decide +kernel
lemma kernel21_0_r5_4_eq : ∀ k : Fin 16, kernel21_0Expr 5 4 k = kernel21_0_r5_4 k := by decide +kernel
lemma kernel21_0_r5_5_eq : ∀ k : Fin 16, kernel21_0Expr 5 5 k = kernel21_0_r5_5 k := by decide +kernel
lemma kernel21_0_r5_6_eq : ∀ k : Fin 16, kernel21_0Expr 5 6 k = kernel21_0_r5_6 k := by decide +kernel
lemma kernel21_0_r5_7_eq : ∀ k : Fin 16, kernel21_0Expr 5 7 k = kernel21_0_r5_7 k := by decide +kernel
lemma kernel21_0_r5_8_eq : ∀ k : Fin 16, kernel21_0Expr 5 8 k = kernel21_0_r5_8 k := by decide +kernel
lemma kernel21_0_r5_9_eq : ∀ k : Fin 16, kernel21_0Expr 5 9 k = kernel21_0_r5_9 k := by decide +kernel
lemma kernel21_0_r5_10_eq : ∀ k : Fin 16, kernel21_0Expr 5 10 k = kernel21_0_r5_10 k := by decide +kernel
lemma kernel21_0_r5_11_eq : ∀ k : Fin 16, kernel21_0Expr 5 11 k = kernel21_0_r5_11 k := by decide +kernel
lemma kernel21_0_r5_12_eq : ∀ k : Fin 16, kernel21_0Expr 5 12 k = kernel21_0_r5_12 k := by decide +kernel
lemma kernel21_0_r5_13_eq : ∀ k : Fin 16, kernel21_0Expr 5 13 k = kernel21_0_r5_13 k := by decide +kernel
lemma kernel21_0_r5_14_eq : ∀ k : Fin 16, kernel21_0Expr 5 14 k = kernel21_0_r5_14 k := by decide +kernel
lemma kernel21_0_r5_15_eq : ∀ k : Fin 16, kernel21_0Expr 5 15 k = kernel21_0_r5_15 k := by decide +kernel
lemma kernel21_0_r5_eq (i k : Fin 16) : kernel21_0Expr 5 i k = kernel21_0_r5 i k := by
  fin_cases i
  · exact kernel21_0_r5_0_eq k
  · exact kernel21_0_r5_1_eq k
  · exact kernel21_0_r5_2_eq k
  · exact kernel21_0_r5_3_eq k
  · exact kernel21_0_r5_4_eq k
  · exact kernel21_0_r5_5_eq k
  · exact kernel21_0_r5_6_eq k
  · exact kernel21_0_r5_7_eq k
  · exact kernel21_0_r5_8_eq k
  · exact kernel21_0_r5_9_eq k
  · exact kernel21_0_r5_10_eq k
  · exact kernel21_0_r5_11_eq k
  · exact kernel21_0_r5_12_eq k
  · exact kernel21_0_r5_13_eq k
  · exact kernel21_0_r5_14_eq k
  · exact kernel21_0_r5_15_eq k
lemma kernel21_0_eq (j : Fin 6) (i k : Fin 16) : kernel21_0Expr j i k = kernel21_0 j i k := by
  fin_cases j
  · exact kernel21_0_r0_eq i k
  · exact kernel21_0_r1_eq i k
  · exact kernel21_0_r2_eq i k
  · exact kernel21_0_r3_eq i k
  · exact kernel21_0_r4_eq i k
  · exact kernel21_0_r5_eq i k
lemma kernel21_0_contains_g_oai (j : Fin 6) (i k : Fin 16) :
    (kernel21_0 j i k).Contains (lambda (quadraturePoint j.val (16*i.val+k.val))*
      Complex.exp (Complex.I*Real.pi*z (quadraturePoint j.val (16*i.val+k.val))*(21:ℕ))*
      (if false then Complex.I*Real.pi*z (quadraturePoint j.val (16*i.val+k.val)) else 1)) := by
  rw [← kernel21_0_eq]
  unfold kernel21_0Expr
  have hl := (gridRows_contains_g j i k).2.1
  rw [pointLambda_eq_g] at hl
  have hh := CBox.contains_mul_g hl (trans21_contains j i k)
  simpa only [Bool.false_eq_true,ite_false, if_false,mul_one] using hh
end SharpPlanar.CachedData

end OAI
end

theorem solution : type_of% @OAI.SharpPlanar.CachedData.kernel21_0_contains_g_oai := @OAI.SharpPlanar.CachedData.kernel21_0_contains_g_oai
