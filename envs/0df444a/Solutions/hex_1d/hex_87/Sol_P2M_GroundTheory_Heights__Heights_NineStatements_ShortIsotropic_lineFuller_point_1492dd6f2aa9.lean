-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_lineFuller_point_1492dd6f2aa9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:47:08.474354+00:00
-- url     : https://prove2.me/submissions/54234481-2ac1-4dbb-9b65-ddd5ad022059

import Mathlib
import Definitions.hex_68.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_Objects
import Definitions.hex_3b.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ShortIsotropic
import Theorems.hex_32.hex_28.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_mCoordIdeal_yLine_1445442fc678


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)] {Em : Type} [Field Em] [NumberField Em] [IsCMField Em]
open GroundTheory.Heights₂.Heights.NineStatements.ShortIsotropic
namespace GroundTheory.Heights₂.Heights.NineStatements.ShortIsotropic
theorem _root_.solution : (fun _ => (1 : ℂ)) ∈
    mcPts (mCoordIdeal LineFuller.lineFullerZero.y) \ LineFuller.lineFullerZero.Bd := by
  refine ⟨⟨fun _ => ⟨0, one_ne_zero⟩, fun f hf => ?_⟩, fun h => h⟩
  change f ∈ mCoordIdeal Line.yLine at hf
  rw [Line.mCoordIdeal_yLine, Ideal.mem_bot] at hf
  simp [hf]
end GroundTheory.Heights₂.Heights.NineStatements.ShortIsotropic
