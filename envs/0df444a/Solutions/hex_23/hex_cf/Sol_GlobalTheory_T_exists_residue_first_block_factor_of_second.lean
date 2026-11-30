-- Prove2me | solution 1 for GlobalTheory.T.exists_residue_first_block_factor_of_second
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:39:06.668665+00:00
-- url     : https://prove2.me/submissions/5c72ba45-ea75-4fff-8530-a8841ab468a9

import Mathlib
import Definitions.hex_ab.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidueTopFactorThroughBottom
import Mathlib
import Definitions.hex_45.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidueTopFactorThroughBottomStatement
import Theorems.hex_01.hex_e0.Thm_GlobalTheory_residue_top_factor_through_bottom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsLocalRing O] (r t : ℕ) (U : Submodule O (Fin r ⊕ Fin t → O)) (a : Fin r → IsLocalRing.ResidueField O), (∀ u ∈ U, (∀ i, IsLocalRing.residue O (u (Sum.inr i)) = 0) → a ⬝ᵥ (fun i => IsLocalRing.residue O (u (Sum.inl i))) = 0) → ∀ g : Matrix (Fin r) (Fin r) (IsLocalRing.ResidueField O), (∀ v, a ⬝ᵥ v = 0 → g.mulVec v = v) → ∃ b : Matrix (Fin r) (Fin t) (IsLocalRing.ResidueField O), ∀ u ∈ U, g.mulVec (fun i => IsLocalRing.residue O (u (Sum.inl i))) + b.mulVec (fun i => IsLocalRing.residue O (u (Sum.inr i))) = (fun i => IsLocalRing.residue O (u (Sum.inl i))) := by
  first | exact @GlobalTheory.residue_top_factor_through_bottom | exact GlobalTheory.residue_top_factor_through_bottom | (intros; apply GlobalTheory.residue_top_factor_through_bottom <;> assumption)
end _root_.GlobalTheory.T
