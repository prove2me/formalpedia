-- Prove2me | solution 1 for GlobalTheory.T.U1_add_mul_U1_sub_at_zero_eq_wpF_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:30:21.014312+00:00
-- url     : https://prove2.me/submissions/90d5deae-30d9-48d4-bb45-09047b0712eb

import Mathlib
import Definitions.hex_10.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TranslateModifiedSigmaAddMulSubAtZero
import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_d7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Cval
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_ba.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormNatCastLe
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TranslateModifiedSigmaAddMulSubAtZeroStatement
import Theorems.hex_bb.hex_a9.Thm_GlobalTheory_translate_modifiedSigma_add_mul_sub_at_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Λ : AddSubgroup ℂ), GlobalTheory.EvenTheta.IsLat Λ → ∀ P Q : ℂ, P ∉ Λ → Q ∉ Λ → U1 Λ (P + Q) (sgStar Λ) 0 * U1 Λ (P - Q) (sgStar Λ) 0 = (wpF Λ Q - wpF Λ P) * U1 Λ P (sgStar Λ) 0 ^ 2 * U1 Λ Q (sgStar Λ) 0 ^ 2 := by
  first | exact @GlobalTheory.translate_modifiedSigma_add_mul_sub_at_zero | exact GlobalTheory.translate_modifiedSigma_add_mul_sub_at_zero | (intros; apply GlobalTheory.translate_modifiedSigma_add_mul_sub_at_zero <;> assumption)
end _root_.GlobalTheory.T
