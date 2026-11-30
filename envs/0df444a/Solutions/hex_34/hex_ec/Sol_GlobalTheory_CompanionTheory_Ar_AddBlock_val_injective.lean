-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.AddBlock.val_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:34:24.262128+00:00
-- url     : https://prove2.me/submissions/1359c29f-0609-4c24-9cb2-1f273ff913e8

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_0b.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsProductRefinement
import Theorems.hex_33.hex_a4.Thm_GlobalTheory_CompanionTheory_Ar_AddBlock_genMap_germ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.AddBlock
open TopologicalSpace Opposite
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X)
variable {ξ}
namespace GlobalTheory.CompanionTheory.Ar.AddBlock
theorem _root_.solution (hgen : IsCptGen ξ) (V : X.Opens) (hV : genPt ξ ∈ V)
    (hcl : ∀ q ∈ V, genPt ξ ⤳ q) : Function.Injective (val ξ V hV) := by
  intro f g hfg
  refine TopCat.Presheaf.section_ext X.sheaf V f g fun q hq => ?_
  apply hgen.inj ⟨q, hcl q hq⟩
  exact (genMap_germ ξ V hV ⟨q, hcl q hq⟩ hq f).trans
    (hfg.trans (genMap_germ ξ V hV ⟨q, hcl q hq⟩ hq g).symm)
end GlobalTheory.CompanionTheory.Ar.AddBlock
