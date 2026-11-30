-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.AddBlock.basicOpen_le_chartOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T09:16:05.930896+00:00
-- url     : https://prove2.me/submissions/4816ac43-c895-4f19-86c1-4fee04a7e3af

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_0b.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsProductRefinement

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
variable {κ' : Type} (U : X.Opens) (hξ : genPt ξ ∈ U) (s : κ' → Ω) (i : κ')
variable {U hξ s i}
namespace GlobalTheory.CompanionTheory.Ar.AddBlock
theorem _root_.solution {g : Γ(X, U)} (hg : g ∈ denoms U hξ s i) :
    X.basicOpen g ≤ chartOpen U hξ s i :=
  le_iSup (fun g : denoms U hξ s i => X.basicOpen g.1) ⟨g, hg⟩
end GlobalTheory.CompanionTheory.Ar.AddBlock
