-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_BirationalJoin_segre_ratio_mem_fnField_6f06d9cd0dd0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:19:26.836352+00:00
-- url     : https://prove2.me/submissions/8901cbb8-fe22-4217-9fcd-b77ad4e560d2

import Mathlib
import Definitions.hex_7a.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_InhabitLine
import Definitions.hex_69.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinBirationalJoin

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (chartRing)
open IndefiniteRowSideFullHecke.NumbersDVR.Bundles (joinCoord fnField)
variable {O : Type} [CommRing O] {Ω : Type} [Field Ω] [Algebra O Ω]
  {K : Type} [Fintype K] {ι : K → Type} {K₂ : Type} [Fintype K₂] {ι₂ : K₂ → Type}
omit [Fintype K]
namespace GroundTheory.Heights₂.Heights.NumbersDVR
namespace BirationalJoin
theorem _root_.solution (y : (Σ k, ι k) → Ω) (w : (Σ k, ι₂ k) → Ω)
    (c₁ c₂ : ∀ k, ι₂ k) : segreVec w c₁ / segreVec w c₂ ∈ fnField O (joinCoord y w) := by
  unfold segreVec
  rw [← Finset.prod_div_distrib]
  refine Subfield.prod_mem _ fun k _ => ?_
  apply Subfield.subset_closure
  refine Or.inr ⟨⟨Sum.inr k, c₁ k, c₂ k⟩, rfl⟩
end BirationalJoin
end GroundTheory.Heights₂.Heights.NumbersDVR
