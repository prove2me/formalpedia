-- Prove2me | solution 1 for GlobalTheory.PrimitiveOverValuationRing.isIso_of_flat_of_closedPoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:27:20.20129+00:00
-- url     : https://prove2.me/submissions/51bf2756-a801-481f-a127-b818e0a11808

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_ba.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelAmpleIffVeryAmpleBy
import Definitions.hex_b4.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOfQuasiAffine
import Definitions.hex_3c.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsClosedSubschemeTranslationKernelStatement
import Definitions.hex_87.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FlatKernelPolarisationCosetsOverDVRStatement
import Definitions.hex_b9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPointPrimitiveBundleEqTranslatePpavStatement
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_f3.hex_92.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsIsoOfFlatOfClosedPoint
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.PrimitiveOverValuationRing
open GlobalTheory.CechPic
namespace GlobalTheory.PrimitiveOverValuationRing
theorem _root_.solution {V : Type} [CommRing V] [IsLocalRing V] [_root_.IsReduced V] {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of V)) [IsClosedImmersion q] [Flat q] (h : X) (hh : q h = IsLocalRing.closedPoint V) :
    IsIso q := by
  have : Surjective q := ⟨fun s => by
    obtain ⟨y, -, hy⟩ := Flat.generalizingMap q (a := h) (b := s) (by
      rw [hh]; exact IsLocalRing.specializes_closedPoint s)
    exact ⟨y, hy⟩⟩
  exact isIso_of_isClosedImmersion_of_surjective q
end GlobalTheory.PrimitiveOverValuationRing
