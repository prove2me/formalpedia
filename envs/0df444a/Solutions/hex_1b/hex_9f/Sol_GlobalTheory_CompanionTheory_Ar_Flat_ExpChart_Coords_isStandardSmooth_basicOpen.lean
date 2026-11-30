-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.ExpChart.Coords.isStandardSmooth_basicOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:36:26.024045+00:00
-- url     : https://prove2.me/submissions/470ca703-6818-40d8-9871-388fe37d25c9

import Mathlib
import Definitions.hex_a7.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OneLeftSpMap
import Definitions.hex_99.hex_82.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AppLEBasicOpenIsStandardSmooth
import Definitions.hex_60.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsDualElements
import Definitions.hex_cf.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerivationVanishingConstants
import Definitions.hex_6d.hex_30.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsExpChartStandardSmooth
import Theorems.hex_4e.hex_a5.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpChart_Coords_res_cst
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExpChart GlobalTheory.CompanionTheory.Ar.Flat.ExpChart.Coords
open GlobalTheory.HolHom GlobalTheory.CompanionTheory.Ar.Flat.ExpChart
variable {R C D : Type} [CommRing R] [CommRing C] [CommRing D]
variable (G : Over (Sp R)) [GrpObj G]
variable {G} {E : Type} [AddCommGroup E] [Module R E]
namespace GlobalTheory.CompanionTheory.Ar.Flat.ExpChart.Coords
theorem _root_.solution {X : Scheme.{0}} (p : X ⟶ Sp R) {U : X.Opens} (hU : IsAffineOpen U)
    (h : (cst p U).IsStandardSmooth) (s : Γ(X, U)) : (cst p (X.basicOpen s)).IsStandardSmooth := by
  have := hU.isLocalization_basicOpen s
  have h1 : (algebraMap Γ(X, U) Γ(X, X.basicOpen s)).IsStandardSmoothOfRelativeDimension 0 :=
    RingHom.IsStandardSmoothOfRelativeDimension.algebraMap_isLocalizationAway s
  have h2 := RingHom.IsStandardSmooth.comp (RingHom.IsStandardSmoothOfRelativeDimension.isStandardSmooth 0 _ h1) h
  have e : (algebraMap Γ(X, U) Γ(X, X.basicOpen s)).comp (cst p U) = cst p (X.basicOpen s) :=
    RingHom.ext fun a => res_cst p (X.basicOpen_le s) a
  rwa [e] at h2
end GlobalTheory.CompanionTheory.Ar.Flat.ExpChart.Coords
