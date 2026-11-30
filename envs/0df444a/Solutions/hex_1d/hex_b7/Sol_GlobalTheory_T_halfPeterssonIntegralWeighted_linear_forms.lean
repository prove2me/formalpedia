-- Prove2me | solution 1 for GlobalTheory.T.halfPeterssonIntegralWeighted_linear_forms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:02:55.587196+00:00
-- url     : https://prove2.me/submissions/a31f3c3e-a61f-448b-bd23-36c04c7c2659

import Mathlib
import Definitions.hex_36.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HalfPeterssonIntegralWeightedLinearForms
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_a3.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HalfPeterssonIntegralWeightedLinearFormsStatement
import Theorems.hex_ab.hex_16.Thm_GlobalTheory_EisM_pet_linear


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
theorem _root_.solution : ∀ (k L L' N : ℕ) (ε : DirichletCharacter ℂ N) (ρ : ℍ → ℝ), 1 ≤ k → 0 < L' → N ∣ L' → Wt L ρ → (∀ (h a b : ℕ → ℂ) (x y : ℂ), CF k L' (ch ε) h → PolyB a → PolyB b → pet k ρ (qs h) (qs (x • a + y • b)) = x * pet k ρ (qs h) (qs a) + y * pet k ρ (qs h) (qs b)) ∧ ∀ (h h' a : ℕ → ℂ) (x y : ℂ), CF k L' (ch ε) h → CF k L' (ch ε) h' → PolyB a → pet k ρ (fun τ => x * qs h τ + y * qs h' τ) (qs a) = conj x * pet k ρ (qs h) (qs a) + conj y * pet k ρ (qs h') (qs a) := by
  first | exact @GlobalTheory.EisM.pet_linear | exact GlobalTheory.EisM.pet_linear | (intros; apply GlobalTheory.EisM.pet_linear <;> assumption)
end _root_.GlobalTheory.T
