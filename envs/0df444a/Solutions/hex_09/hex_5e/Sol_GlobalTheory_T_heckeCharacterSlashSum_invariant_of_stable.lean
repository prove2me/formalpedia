-- Prove2me | solution 1 for GlobalTheory.T.heckeCharacterSlashSum_invariant_of_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:46:05.005603+00:00
-- url     : https://prove2.me/submissions/8115e2ad-e109-42ae-9c9c-434406739628

import Mathlib
import Definitions.hex_8c.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeCharacterSlashSumInvariantOfStable
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_75.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeCharacterSlashSumInvariantOfStableStatement
import Theorems.hex_9d.hex_7f.Thm_GlobalTheory_EisM_hsum_inv_of_stable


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
theorem _root_.solution : ∀ (k L L' N : ℕ) (ε : DirichletCharacter ℂ N) (Δ : Set M2) (ι : Type) [Fintype ι] (β : ι → M2) (f : ℍ → ℂ), 1 ≤ k → N ∣ L → N ∣ L' → (∀ δ ∈ Δ, 0 < δ.det ∧ (N : ℤ) ∣ δ 1 0) → (∀ δ ∈ Δ, ∀ γ : SL(2, ℤ), (L' : ℤ) ∣ γ 1 0 → δ * (γ : M2) ∈ Δ) → LRep L Δ β → Inv k L (ch ε) f → Inv k L' (ch ε) (hsum k (ch ε) β f) := by
  first | exact @GlobalTheory.EisM.hsum_inv_of_stable | exact GlobalTheory.EisM.hsum_inv_of_stable | (intros; apply GlobalTheory.EisM.hsum_inv_of_stable <;> assumption)
end _root_.GlobalTheory.T
