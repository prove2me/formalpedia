-- Prove2me | solution 1 for GlobalTheory.T.eichlerIntegralFromI_finset_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:44:12.850401+00:00
-- url     : https://prove2.me/submissions/4889dc68-289a-4eb2-9ef6-0d27ca2dffd8

import Mathlib
import Definitions.hex_21.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerIntegralFromIFinsetSum
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_5f.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerIntegralFromIFinsetSumStatement
import Theorems.hex_b5.hex_a9.Thm_GlobalTheory_EichlerSum_eichler_finset_sum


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
theorem _root_.solution : ∀ (w : ℕ) {ι : Type} [Fintype ι] (g : ι → ℍ → ℂ), (∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (g i)) → ∀ τ : ℍ, eichler w (∑ i, g i) τ = ∑ i, eichler w (g i) τ := by
  first | exact @GlobalTheory.EichlerSum.eichler_finset_sum | exact GlobalTheory.EichlerSum.eichler_finset_sum | (intros; apply GlobalTheory.EichlerSum.eichler_finset_sum <;> assumption)
end _root_.GlobalTheory.T
