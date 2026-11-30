-- Prove2me | solution 1 for GlobalTheory.T.evalDiag_polyValued_invariant_translation_T_zpow_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:46:58.935295+00:00
-- url     : https://prove2.me/submissions/89693f0a-d105-4f80-8c88-7eeefa01c5b8

import Mathlib
import Definitions.hex_26.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalDiagPolyValuedInvariantTranslationTZpowMul
import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_50.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalDiagPolyValuedInvariantTranslationTZpowMulStatement
import Theorems.hex_d0.hex_e0.Thm_GlobalTheory_HeckeFamilyMatrices_evalDiag_T_invariant


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (w n : ℕ) (V : ℍ → ℂ[X]), (∀ τ, V τ ∈ degreeLT ℂ (w + 1)) → (∀ τ : ℍ, slP w (mat (ModularGroup.T ^ (n : ℤ))) (V (ModularGroup.T ^ (n : ℤ) • τ)) = V τ) → ∀ (m : ℤ) (τ : ℍ), (V (ModularGroup.T ^ ((n : ℤ) * m) • τ)).eval ((ModularGroup.T ^ ((n : ℤ) * m) • τ : ℍ) : ℂ) = (V τ).eval (τ : ℂ) := by
  first | exact @GlobalTheory.HeckeFamilyMatrices.evalDiag_T_invariant | exact GlobalTheory.HeckeFamilyMatrices.evalDiag_T_invariant | (intros; apply GlobalTheory.HeckeFamilyMatrices.evalDiag_T_invariant <;> assumption)
end _root_.GlobalTheory.T
