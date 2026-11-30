-- Prove2me | solution 1 for GlobalTheory.T.coeffHeckeVOperator_polynomialGrowth_qExpansion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:06:43.121466+00:00
-- url     : https://prove2.me/submissions/75932ab3-3da8-4da0-bc5e-842b9b3e446a

import Mathlib
import Definitions.hex_92.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffHeckeVOperatorPolynomialGrowthQExpansion
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_41.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffHeckeVOperatorPolynomialGrowthQExpansionStatement
import Theorems.hex_b4.hex_e4.Thm_GlobalTheory_EisM_Vo_polyB_qs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) (a : ℕ → ℂ), 0 < l → PolyB a → PolyB (Vo l a) ∧ ∀ τ σ : ℍ, (σ : ℂ) = l * τ → qs (Vo l a) τ = qs a σ := by
  first | exact @GlobalTheory.EisM.Vo_polyB_qs | exact GlobalTheory.EisM.Vo_polyB_qs | (intros; apply GlobalTheory.EisM.Vo_polyB_qs <;> assumption)
end _root_.GlobalTheory.T
