-- Prove2me | solution 1 for GlobalTheory.T.ramificationJumpSum_add_two_mul_differentExponent_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:03:40.594511+00:00
-- url     : https://prove2.me/submissions/485e7ac8-1509-43b7-8ce5-23fca67cb987

import Mathlib
import Definitions.hex_b7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RamificationJumpSumAddTwoMulDifferentExponentLe
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_2a.hex_25.Def_GroundTheory_LocalFields_DifferentGalois
import Definitions.hex_bf.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RamificationJumpSumAddTwoMulDifferentExponentLeStatement
import Theorems.hex_58.hex_a2.Thm_GlobalTheory_PMon_Ram_jumpSum_add_two_mul_differentExponent_fixedField_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GlobalTheory.PMon.Ram
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F L : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra F L] [ValuativeExtension F L] [FiniteDimensional F L] [IsGalois F L] (J : Subgroup (L ≃ₐ[F] L)), jumpSum (wild F L) ⊤ J + 2 * differentExponent ↥(IntermediateField.fixedField J) L ≤ 2 * differentExponent F L := by
  first | exact @GlobalTheory.PMon.Ram.jumpSum_add_two_mul_differentExponent_fixedField_le | exact GlobalTheory.PMon.Ram.jumpSum_add_two_mul_differentExponent_fixedField_le | (intros; apply GlobalTheory.PMon.Ram.jumpSum_add_two_mul_differentExponent_fixedField_le <;> assumption)
end _root_.GlobalTheory.T
