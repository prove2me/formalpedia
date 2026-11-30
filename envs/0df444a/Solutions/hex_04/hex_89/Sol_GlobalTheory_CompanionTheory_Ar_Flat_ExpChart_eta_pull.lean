-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.ExpChart.eta_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:03:36.163945+00:00
-- url     : https://prove2.me/submissions/a307d0f1-0227-4a97-9f51-8ad8d40fd16d

import Mathlib
import Definitions.hex_a7.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OneLeftSpMap
import Definitions.hex_11.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushRProdPtsResP
import Definitions.hex_3b.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasisBaseChange
import Definitions.hex_cf.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerivationVanishingConstants
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_6d.hex_55.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Chart_one_left__f4b8b6e904c4
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExpChart
open GlobalTheory.HolHom
open scoped CategoryTheory.Obj
namespace GlobalTheory.CompanionTheory.Ar.Flat.ExpChart
theorem _root_.solution {R : Type} [CommRing R] (G : Over (Sp R)) [GrpObj G] (φ : R →+* ℂ) :
    (η[(Over.pullback (spMap φ)).obj G]).left ≫ pullback.fst G.hom (spMap φ) =
      (1 : Over.mk (spMap φ) ⟶ G).left := by
  have h1 := congrArg (fun q => Over.Hom.left q) (map_one (pushHom (isGrpPullback_pullback G (spMap φ)) (𝟙_ _)))
  change (1 : 𝟙_ _ ⟶ (Over.pullback (spMap φ)).obj G).left ≫ pullback.fst G.hom (spMap φ) = _ at h1
  rw [Chart.one_left', Chart.one_left'] at h1
  rw [Chart.one_left']
  simpa using h1
end GlobalTheory.CompanionTheory.Ar.Flat.ExpChart
