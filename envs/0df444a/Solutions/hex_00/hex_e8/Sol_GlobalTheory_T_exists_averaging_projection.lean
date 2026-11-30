-- Prove2me | solution 1 for GlobalTheory.T.exists_averaging_projection
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:24:21.057659+00:00
-- url     : https://prove2.me/submissions/163c532c-3a66-46e4-b5a9-0b565d3d3571

import Mathlib
import Definitions.hex_16.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAveragingProjection
import Mathlib
import Definitions.hex_e7.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAveragingProjectionStatement
import Theorems.hex_d6.hex_7c.Thm_GlobalTheory_orbitAverage_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (G V : Type) [Group G] [AddCommGroup V] [Module ℂ V] (π : G →* Module.End ℂ V) (L : Subgroup G) (D : Submodule ℂ V), (∀ l ∈ L, ∀ x ∈ D, π l x ∈ D) → (∀ x ∈ D, (Set.range fun l : L => π (l : G) x).Finite) → ∃ P : D →ₗ[ℂ] D, (∀ x : D, (∀ l ∈ L, π l (x : V) = x) → P x = x) ∧ (∀ x : D, ∀ l ∈ L, π l (P x : V) = P x) ∧ ∀ x y : D, ∃ (s : Finset G) (f : G → G), s.Nonempty ∧ (∀ g ∈ s, g ∈ L) ∧ (P x : V) = (s.card : ℂ)⁻¹ • ∑ g ∈ s, π g (x : V) ∧ (P y : V) = (s.card : ℂ)⁻¹ • ∑ g ∈ s, π g (y : V) ∧ Set.BijOn f (s : Set G) (s : Set G) ∧ ∀ g ∈ s, π g⁻¹ (y : V) = π (f g) (y : V) := by
  first | exact @GlobalTheory.orbitAverage_exists | exact GlobalTheory.orbitAverage_exists | (intros; apply GlobalTheory.orbitAverage_exists <;> assumption)
end _root_.GlobalTheory.T
