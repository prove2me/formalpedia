-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.DegZ.IsoMap.mapPoint_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:31:30.809888+00:00
-- url     : https://prove2.me/submissions/7f4f1fb4-1fd4-44e4-9cc2-97c81518de4e

import Mathlib
import Definitions.hex_38.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsSubMemEigW
import Definitions.hex_f8.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_BiextChangeSecondFactor
import Definitions.hex_09.hex_80.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionHiddenFirst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CompanionTheory.Ar.Flat.DegZ
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.DegZ GlobalTheory.CompanionTheory.Ar.Flat.DegZ.IsoMap
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB.LogPf ReciprocityTheory.ChartRestriction.G.PullbackSections.CVA
variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {d : ℕ}
variable {O : Type} [CommRing O] [StarRing O]
variable {f} {B : Germ.FB R d O} {C : Germ.FB S d O}
namespace GlobalTheory.CompanionTheory.Ar.Flat.DegZ.IsoMap
theorem _root_.solution (h : IsMapOf f B C) (a : O) : mP f (B.A.act a) = C.A.act a := by
  funext i
  exact (h.act a i).symm
end GlobalTheory.CompanionTheory.Ar.Flat.DegZ.IsoMap
