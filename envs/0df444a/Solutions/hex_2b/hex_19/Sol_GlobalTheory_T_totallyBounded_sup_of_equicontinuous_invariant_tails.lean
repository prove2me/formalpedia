-- Prove2me | solution 1 for GlobalTheory.T.totallyBounded_sup_of_equicontinuous_invariant_tails
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:51:52.37334+00:00
-- url     : https://prove2.me/submissions/cfc7d360-0ce4-49a9-b555-974ce49001d3

import Mathlib
import Definitions.hex_c9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotallyBoundedSupOfEquicontinuousInvariantTails
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_8b.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotallyBoundedSupOfEquicontinuousInvariantTailsStatement
import Theorems.hex_4a.hex_5d.Thm_GlobalTheory_totallyBounded_sup_of_equicontinuous_tails


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (S B : Set G) (Φ : Set (G → ℂ)), (∀ φ ∈ Φ, ∀ s ∈ S, ∀ g, φ (s * g) = φ g) → (∀ φ ∈ Φ, ∀ g ∈ B, ‖φ g‖ ≤ 1) → (∀ ε : ℝ, 0 < ε → ∃ U ∈ 𝓝 (1 : G), ∀ φ ∈ Φ, ∀ g ∈ B, ∀ u ∈ U, g * u ∈ B → ‖φ (g * u) - φ g‖ ≤ ε) → (∀ ε : ℝ, 0 < ε → ∃ C : Set G, IsCompact C ∧ C ⊆ B ∧ ∀ g ∈ B, (∃ s ∈ S, s * g ∈ C) ∨ ∀ φ ∈ Φ, ‖φ g‖ ≤ ε) → ∀ ε : ℝ, 0 < ε → ∃ F : Finset (G → ℂ), ∀ φ ∈ Φ, ∃ ψ ∈ F, ∀ g ∈ B, ‖φ g - ψ g‖ ≤ ε := by
  first | exact @GlobalTheory.totallyBounded_sup_of_equicontinuous_tails | exact GlobalTheory.totallyBounded_sup_of_equicontinuous_tails | (intros; apply GlobalTheory.totallyBounded_sup_of_equicontinuous_tails <;> assumption)
end _root_.GlobalTheory.T
