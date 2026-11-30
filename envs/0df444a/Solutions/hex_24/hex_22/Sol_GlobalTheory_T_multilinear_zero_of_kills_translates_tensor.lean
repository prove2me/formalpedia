-- Prove2me | solution 1 for GlobalTheory.T.multilinear_zero_of_kills_translates_tensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:44:14.407634+00:00
-- url     : https://prove2.me/submissions/45e8f0be-7ebc-4837-90af-fd7b42447d51

import Mathlib
import Definitions.hex_9b.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultilinearZeroOfKillsTranslatesTensor
import Mathlib
import Definitions.hex_c0.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultilinearZeroOfKillsTranslatesTensorStatement
import Theorems.hex_d6.hex_1c.Thm_GlobalTheory_DensityMultiPlace_multilinear_translates_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] (H : ι → Type) [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)] (G : ι → Type) [∀ i, Group (G i)] (π : ∀ i, G i →* (H i →L[ℂ] H i)), (∀ i g x, ‖π i g x‖ = ‖x‖) → (∀ i, ∀ B : H i →L[ℂ] H i, (∀ g, B.comp (π i g) = (π i g).comp B) → ∃ c : ℂ, B = c • ContinuousLinearMap.id ℂ (H i)) → ∀ (Sm : ∀ i, Submodule ℂ (H i)), (∀ i, Dense (Sm i : Set (H i))) → ∀ (hinv : ∀ i g, ∀ x ∈ Sm i, π i g x ∈ Sm i) (L : MultilinearMap ℂ (fun i => Sm i) ℂ) (C : ℝ), (∀ v, ‖L v‖ ≤ C * ∏ i, ‖(v i : H i)‖) → ∀ (n : ℕ) (c : Fin n → ℂ) (v : Fin n → ∀ i, Sm i), (∀ g : ∀ i, G i, ∑ j, c j * L (fun i => ⟨π i (g i) (v j i), hinv i (g i) _ (v j i).2⟩) = 0) → ∀ (φ : ∀ i, H i) (u : ∀ i, Sm i), (∑ j, c j * ∏ i, ⟪φ i, (v j i : H i)⟫_ℂ) * L u = 0 := by
  first | exact @GlobalTheory.DensityMultiPlace.multilinear_translates_zero | exact GlobalTheory.DensityMultiPlace.multilinear_translates_zero | (intros; apply GlobalTheory.DensityMultiPlace.multilinear_translates_zero <;> assumption)
end _root_.GlobalTheory.T
