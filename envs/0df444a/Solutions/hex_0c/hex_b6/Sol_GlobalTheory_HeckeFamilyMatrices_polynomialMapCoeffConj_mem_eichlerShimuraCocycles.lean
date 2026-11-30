-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.polynomialMapCoeffConj_mem_eichlerShimuraCocycles
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:21:04.408842+00:00
-- url     : https://prove2.me/submissions/73e2e790-8f42-4cf6-8b8b-ff011997148f

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_bd.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerShimuraConjCocyclesCoboundariesPeriodSmul
import Theorems.hex_2b.hex_82.Thm_GlobalTheory_HeckeFamilyMatrices_polySlash_map_conj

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
open GlobalTheory GlobalTheory.HeckeFamilyMatrices
namespace GlobalTheory.HeckeFamilyMatrices
theorem _root_.solution (Γ : Subgroup SL(2, ℤ)) (w : ℕ) (z : Γ → ℂ[X]) (hz : z ∈ Z1 Γ w) : cj z ∈ Z1 Γ w := by
  obtain ⟨h1, h2⟩ := hz
  refine ⟨fun γ => ?_, fun γ δ => ?_⟩
  · have := h1 γ
    rw [mem_degreeLT] at this ⊢
    exact lt_of_le_of_lt (degree_map_le) this
  · simp only [cj, h2, Polynomial.map_add, polySlash_map_conj]
end GlobalTheory.HeckeFamilyMatrices
