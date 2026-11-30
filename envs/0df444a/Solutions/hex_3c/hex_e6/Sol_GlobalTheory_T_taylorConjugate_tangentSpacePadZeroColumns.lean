-- Prove2me | solution 1 for GlobalTheory.T.taylorConjugate_tangentSpacePadZeroColumns
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:09:27.456132+00:00
-- url     : https://prove2.me/submissions/c357e356-c22d-4649-a5ae-4e2d4d437869

import Mathlib
import Definitions.hex_37.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TaylorConjugateTangentSpacePadZeroColumns
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_44.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableComb
import Definitions.hex_98.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TaylorConjugateTangentSpacePadZeroColumnsStatement
import Theorems.hex_81.hex_80.Thm_GlobalTheory_ConjRestrict_fnConj_pad
import Theorems.hex_1f.hex_8d.Thm_GlobalTheory_GalTheta_IsTr_pad


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.GalTheta
open scoped BigOperators
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (N N' m : ℕ) (M : IntermediateField ℚ ℂ) (ρ : M →ₐ[ℚ] ℂ) (G : VC D (N + m) N' → ℂ), Differentiable ℂ G → fnConj D M ρ (fun z : VC D N N' => G (pad D m z)) = fun z => fnConj D M ρ G (pad D m z) := by
  first | exact @GlobalTheory.ConjRestrict.fnConj_pad | exact GlobalTheory.ConjRestrict.fnConj_pad | (intros; apply GlobalTheory.ConjRestrict.fnConj_pad <;> assumption)
end _root_.GlobalTheory.T
