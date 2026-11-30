-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.GagaC.exists_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:06:05.625068+00:00
-- url     : https://prove2.me/submissions/6d80b226-d21b-42d2-b6a1-b81373d69e88

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_81.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializesOfSpecializes
import Definitions.hex_fc.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueSection
import Definitions.hex_a6.hex_e0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_UnLocal
import Definitions.hex_92.hex_08.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UnitAtDivOfIsGenAt
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
open ReciprocityTheory.ChartRestriction.G.TB.ValAt ReciprocityTheory.ChartRestriction.G.PullbackSections
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.GagaC
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X}
variable {R : Type} [CommRing R] [IsLocalRing R]
namespace GlobalTheory.CompanionTheory.Ar.Flat.GagaC
theorem _root_.solution {q : X} (h : genPt ξ ⤳ q) {a : Ω} (ha : a ∈ regAt ξ ⟨q, h⟩) (M : X.Opens) (hM : q ∈ M) :
    ∃ (N : X.Opens) (hq : q ∈ N) (v : Γ(X, N)), N ≤ M ∧ genMap ξ ⟨q, h⟩ (X.presheaf.germ N q hq v) = a := by
  obtain ⟨s, rfl⟩ := ha
  obtain ⟨N, hq, v, hv⟩ := TopCat.Presheaf.germ_exist X.presheaf s
  refine ⟨N ⊓ M, ⟨hq, hM⟩, X.presheaf.map (homOfLE inf_le_left).op v, inf_le_right, ?_⟩
  have e : X.presheaf.germ (N ⊓ M) q ⟨hq, hM⟩ (X.presheaf.map (homOfLE inf_le_left).op v) =
      X.presheaf.germ N q hq v := TopCat.Presheaf.germ_res_apply _ _ _ _ _
  exact congrArg (genMap ξ ⟨q, h⟩) (e.trans hv)
end GlobalTheory.CompanionTheory.Ar.Flat.GagaC
