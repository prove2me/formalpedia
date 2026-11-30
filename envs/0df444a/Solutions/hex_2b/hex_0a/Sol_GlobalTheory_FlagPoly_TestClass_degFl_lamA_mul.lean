-- Prove2me | solution 1 for GlobalTheory.FlagPoly.TestClass.degFl_lamA_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:59:30.445892+00:00
-- url     : https://prove2.me/submissions/a78d9897-72c0-48d7-8343-706af0c8e839

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_8b.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShiftFunctionalPowerSumStatement
import Definitions.hex_a8.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveClassDegreeComputations
import Theorems.hex_57.hex_41.Thm_GlobalTheory_FlagPoly_TestClass_pLow_add_pHigh
import Theorems.hex_8d.hex_5a.Thm_Formalism_DegreeFormula_PPowSum_degFl_C_mul
import Theorems.hex_8b.hex_20.Thm_Formalism_DegreeFormula_PPowSum_degFl_add
import Theorems.hex_68.hex_51.Thm_Formalism_DegreeFormula_PPowSum_degFl_sum
import Theorems.hex_17.hex_8e.Thm_Formalism_DegreeFormula_degreePowerSumMulEqZero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagPoly GlobalTheory.FlagPoly.TestClass
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
namespace GlobalTheory.FlagPoly.TestClass
theorem _root_.solution (j : ℕ) (Q : Pol ι N) :
    degFl ι N (lamA ι N j * Q) = -2 * ∑ τ : ι, degFl ι N (pLow j τ 1 * Q) := by
  unfold lamA
  rw [Finset.sum_mul, PPowSum.degFl_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have h : (pHigh j τ 1 - pLow j τ 1) * Q = pSum τ 1 * Q + C (-2 : ℝ) * (pLow j τ 1 * Q) := by
    rw [← pLow_add_pHigh j τ 1, map_neg, map_ofNat]; ring
  have h0 : degFl ι N (pSum τ 1 * Q) = 0 := degreePowerSumMulEqZero ι N τ 1 Q le_rfl
  rw [h, PPowSum.degFl_add, PPowSum.degFl_C_mul, h0, zero_add]
end GlobalTheory.FlagPoly.TestClass
