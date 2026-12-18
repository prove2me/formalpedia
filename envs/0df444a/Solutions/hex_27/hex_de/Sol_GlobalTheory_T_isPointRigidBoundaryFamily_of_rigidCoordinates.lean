-- Prove2me | solution 1 for GlobalTheory.T.isPointRigidBoundaryFamily_of_rigidCoordinates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T02:59:24.040711+00:00
-- url     : https://prove2.me/submissions/6d6268a3-559c-48b9-8763-51364d8004b6

import Mathlib
import Definitions.hex_7e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPointRigidBoundaryFamilyOfRigidCoordinates
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_03.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPointRigidBoundaryFamilyOfRigidCoordinatesStatement
import Theorems.hex_3e.hex_ff.Thm_GlobalTheory_PtRigid_pointRigid_of_hasRigidCoords


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H} (Xo : Moduli Dw l) (c : Coeff l) (φ : InvFun (𝓞 E)), ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] (C : MonoFam Xo c φ R), HasRigidCoords C → PointRigid C := by
  first | exact @GlobalTheory.PtRigid.pointRigid_of_hasRigidCoords | exact GlobalTheory.PtRigid.pointRigid_of_hasRigidCoords | (intros; apply GlobalTheory.PtRigid.pointRigid_of_hasRigidCoords <;> assumption)
end _root_.GlobalTheory.T
