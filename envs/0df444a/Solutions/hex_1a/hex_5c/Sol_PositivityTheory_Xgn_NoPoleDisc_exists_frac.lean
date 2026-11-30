-- Prove2me | solution 1 for PositivityTheory.Xgn.NoPoleDisc.exists_frac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:11:56.87371+00:00
-- url     : https://prove2.me/submissions/1a35b56e-ec9f-4e93-b931-9b633833cc46

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c6.hex_54.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsHolomorphicChartAtPoint
import Definitions.hex_07.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpanFinrankMaximalIdealLeNcardOfLeSupSq
import Definitions.hex_d9.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValueLocallyRegularFunction
import Definitions.hex_63.hex_22.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsBisAlt
import Definitions.hex_bd.hex_08.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsHolomorphicDiscAvoidingPole
import Theorems.hex_a7.hex_55.Thm_PositivityTheory_Xgn_NoPoleDisc_genMap_germ
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero
import Theorems.hex_1e.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ZUnit_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv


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
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.NoPoleDisc
open PositivityTheory.Xgn.HolomorphicChart
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X}
namespace PositivityTheory.Xgn.NoPoleDisc
theorem _root_.solution (hξ : IsCptGen ξ) {V : X.Opens} (hV : IsAffineOpen V) (x : Cpt ξ) (hx : x.1 ∈ V)
    [IsDomain (X.presheaf.stalk x.1)] [ValuationRing (X.presheaf.stalk x.1)] {f : Ω} (hf : f ∉ regAt ξ x) :
    ∃ w ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x.1), f * genMap ξ x w = 1 := by
  have hg : genPt ξ ∈ V := x.2.mem_open V.isOpen hx
  obtain ⟨s, rfl⟩ := hξ.bij.2 f
  let := X.presheaf.algebra_section_stalk ⟨genPt ξ, hg⟩
  have := hV.isLocalization_stalk ⟨genPt ξ, hg⟩
  obtain ⟨⟨t, u⟩, h⟩ := IsLocalization.surj (S := X.presheaf.stalk (genPt ξ))
    (hV.primeIdealOf ⟨genPt ξ, hg⟩).asIdeal.primeCompl s
  have hu : genMap ξ x (X.presheaf.germ V x.1 hx u.1) ≠ 0 := by
    rw [genMap_germ V x hx hg]
    exact ((IsLocalization.map_units (X.presheaf.stalk (genPt ξ)) u).map _).ne_zero
  have e : (Scheme.stalkClosedPointTo ξ).hom s * genMap ξ x (X.presheaf.germ V x.1 hx u.1) =
      genMap ξ x (X.presheaf.germ V x.1 hx t) := by
    rw [genMap_germ V x hx hg, genMap_germ V x hx hg]
    let F : X.presheaf.stalk (genPt ξ) →+* Ω := (Scheme.stalkClosedPointTo ξ).hom
    exact (map_mul F s _).symm.trans (congrArg F h)
  generalize (Scheme.stalkClosedPointTo ξ).hom s = f at *
  obtain ⟨w, hw | hw⟩ := ValuationRing.cond (X.presheaf.germ V x.1 hx t) (X.presheaf.germ V x.1 hx u.1)
  · have e' : f * genMap ξ x w = 1 := by
      apply mul_right_cancel₀ hu
      rw [mul_right_comm, e, ← map_mul, hw, _root_.one_mul]
    refine ⟨w, fun ⟨w', hw'⟩ => hf ⟨w'.inv, ?_⟩, e'⟩
    rw [← _root_.one_mul (genMap ξ x _), ← e', _root_.mul_assoc, ← map_mul, ← hw', w'.val_inv, map_one, _root_.mul_one]
  · refine (hf ⟨w, ?_⟩).elim
    apply mul_right_cancel₀ hu
    rw [e, ← hw, map_mul, mul_comm]
end PositivityTheory.Xgn.NoPoleDisc
