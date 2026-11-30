-- Prove2me | solution 1 for GlobalTheory.Mean4.WholeShift.degFl_neg_lamA_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:13:21.079924+00:00
-- url     : https://prove2.me/submissions/a83602b4-b861-4846-adb5-4f86401d82ee

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_b0.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveClIsHomogeneous
import Theorems.hex_93.hex_d2.Thm_GlobalTheory_Mean4_WholeShift_low_add_high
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
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open GlobalTheory GlobalTheory.Mean4 GlobalTheory.Mean4.WholeShift
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
namespace GlobalTheory.Mean4.WholeShift
theorem _root_.solution (j : ℕ) (Q : Pol ι N) :
    degFl ι N (-lamA ι N j * Q) = 2 * ∑ τ : ι, degFl ι N (pLow j τ 1 * Q) := by
  unfold lamA
  rw [← Finset.sum_neg_distrib, Finset.sum_mul, PPowSum.degFl_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have h : -(pHigh j τ 1 - pLow j τ 1) * Q = pSum τ 1 * (-Q) + C (2 : ℝ) * (pLow j τ 1 * Q) := by
    rw [← low_add_high j τ 1, map_ofNat]; ring
  have h0 : degFl ι N (pSum τ 1 * (-Q)) = 0 := degreePowerSumMulEqZero ι N τ 1 (-Q) le_rfl
  rw [h, PPowSum.degFl_add, PPowSum.degFl_C_mul, h0, zero_add]
end GlobalTheory.Mean4.WholeShift
