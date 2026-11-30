-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.AddBlock.span_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:23:21.220305+00:00
-- url     : https://prove2.me/submissions/2f8668a5-e039-4e46-b641-67005869ea93

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_0b.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsProductRefinement
import Theorems.hex_7f.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_AddBlock_exists_common_den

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
theorem _root_.solution [Finite κ'] (hU : IsAffineOpen U) (hcl : ∀ q ∈ U, genPt ξ ⤳ q)
    (hs : ∀ p : Cpt ξ, ∃ j, InChart ξ s j p) : Ideal.span (trace U hξ s) = ⊤ := by
  rw [← hU.iSup_basicOpen_eq_self_iff]
  refine le_antisymm (iSup_le fun _ => X.basicOpen_le _) fun q hq => ?_
  obtain ⟨j, hj0, hj⟩ := hs ⟨q, hcl q hq⟩
  obtain ⟨g, hg, hd⟩ := exists_common_den hU hξ ⟨q, hcl q hq⟩ hq (fun l => s l / s j) hj
  refine Opens.mem_iSup.2 ⟨⟨g, val ξ U hξ g / s j, j, fun l => ?_, ?_⟩, hg⟩
  · obtain ⟨f, hf⟩ := hd l
    exact ⟨f, by rw [← hf]; ring⟩
  · field_simp
end GlobalTheory.CompanionTheory.Ar.AddBlock
