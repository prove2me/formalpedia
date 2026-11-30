-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TieFrame.unitAt_or_of_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:31:43.033858+00:00
-- url     : https://prove2.me/submissions/395329e9-3a53-432e-89ab-7900c27d73ce

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_28.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalization
import Definitions.hex_f6.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermGenPtInjectiveRangeRegAt
import Definitions.hex_52.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SegreChartBundle
import Theorems.hex_b2.hex_90.Thm_GlobalTheory_CompanionTheory_Ar_TieFrame_isUnit_iff_unitAt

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TieFrame
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.TieFrame
theorem _root_.solution (hg : IsCptGen ξ) (p : Cpt ξ) {s t : Ω} (hs : s ∈ regAt ξ p) (ht : t ∈ regAt ξ p)
    (h : unitAt ξ p (s + t)) : unitAt ξ p s ∨ unitAt ξ p t := by
  obtain ⟨s', rfl⟩ := hs
  obtain ⟨t', rfl⟩ := ht
  rw [← map_add, ← isUnit_iff_unitAt (hg.inj p)] at h
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add h with h | h
  · exact Or.inl ((isUnit_iff_unitAt (hg.inj p) _).1 h)
  · exact Or.inr ((isUnit_iff_unitAt (hg.inj p) _).1 h)
end GlobalTheory.CompanionTheory.Ar.TieFrame
