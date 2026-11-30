-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TorusLie.charVal_pullPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:36:51.850615+00:00
-- url     : https://prove2.me/submissions/522cf821-1b72-4a43-bc22-36ce49b51d24

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_b5.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharValMultiplicativeStatement
import Definitions.hex_9d.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsCocharacterLieModel
import Theorems.hex_c7.hex_9e.Thm_GlobalTheory_T_charVal_multiplicative


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TorusLie
variable {S : Scheme.{0}} {X : Type} [AddCommGroup X] {R : Type} [CommRing R]
namespace GlobalTheory.CompanionTheory.Ar.TorusLie
theorem _root_.solution {A A' : Type} [CommRing A] [CommRing A'] (g : A →+* A') {a : Sp A ⟶ S}
    {a' : Sp A' ⟶ S} (h : a' = spMap g ≫ a) (t : Over.mk a ⟶ splitTorus S X) (χ : X) :
    charVal (pullPt g h t) χ = g (charVal t χ) := by
  subst h
  exact (GlobalTheory.T.charVal_multiplicative S X A _).2.2.2.2.2 A' g t _ rfl χ
end GlobalTheory.CompanionTheory.Ar.TorusLie
