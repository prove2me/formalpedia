-- Prove2me | solution 1 for PositivityTheory.Xgf.BaseChangeTangents.spMap_mono_of_fraction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:26:06.193116+00:00
-- url     : https://prove2.me/submissions/7b5a98da-5b41-47d1-9dce-90e881a1395f

import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_44.hex_f4.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_SpMapMonoOfFraction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
noncomputable section
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.BaseChangeTangents
variable {V K : Type} [CommRing V] [CommRing K] (VK : V →+* K) {G : Over (Sp V)} [GrpObj G] {G' : Over (Sp K)}
  [GrpObj G'] {φ' : G'.left ⟶ G.left} (h : IsGrpPullback G' G (spMap VK) φ')
omit [GrpObj G] [GrpObj G']
namespace PositivityTheory.Xgf.BaseChangeTangents
theorem _root_.solution [IsDomain V] [Algebra V K] [IsFractionRing V K] (hVK : VK = algebraMap V K)
    {A : Type} [CommRing A] (f₁ f₂ : Sp A ⟶ Sp K) (e : f₁ ≫ spMap VK = f₂ ≫ spMap VK) : f₁ = f₂ := by
  subst hVK
  haveI : Epi (CommRingCat.ofHom (algebraMap V K)) := IsLocalization.epi (nonZeroDivisors V) K
  haveI : Mono (Scheme.Spec.map (CommRingCat.ofHom (algebraMap V K)).op) := inferInstance
  exact (cancel_mono (Scheme.Spec.map (CommRingCat.ofHom (algebraMap V K)).op)).1 e
end PositivityTheory.Xgf.BaseChangeTangents
