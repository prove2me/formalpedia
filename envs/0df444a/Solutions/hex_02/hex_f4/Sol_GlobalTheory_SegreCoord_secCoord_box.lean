-- Prove2me | solution 1 for GlobalTheory.SegreCoord.secCoord_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T13:59:50.190539+00:00
-- url     : https://prove2.me/submissions/b9c642a2-502c-44f2-8fe0-faad6e651266

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
import Definitions.hex_69.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSegreCoordinates
import Theorems.hex_7e.hex_d0.Thm_GlobalTheory_SegreCoord_loc_of_secCoord
import Theorems.hex_6a.hex_17.Thm_GlobalTheory_SegreCoord_secCoord_of_loc
import Theorems.hex_50.hex_8b.Thm_GlobalTheory_SegreCoord_loc_box
import Theorems.hex_94.hex_ae.Thm_GlobalTheory_SegreCoord_box_killed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.SegreCoord
variable {X : Scheme.{0}} {M : LB X} {σ : Type} {th : σ → M.Sec} {T T' : Type} [CommRing T] [CommRing T']
variable {R : Type} [CommRing R] (I : Ideal (MvPolynomial σ R))
variable {I} {s : X ⟶ Sp R} (H : ProjRep I s M th) {Y : Scheme.{0}} {p q : Y ⟶ X} (hP : IsPullback p q s s)
include H hP
namespace GlobalTheory.SegreCoord
theorem _root_.solution (x : Sp T ⟶ Y) (v₁ v₂ : σ → T) (h₁ : SecCoord M th (x ≫ p) v₁) (h₂ : SecCoord M th (x ≫ q) v₂) :
    SecCoord (boxLB M p q) (boxTh th p q) x (fun i => v₁ i.1 * v₂ i.2) := by
  have hl := loc_box p q (loc_of_secCoord h₁) (loc_of_secCoord h₂)
  have hx : x ≫ p ≫ s = spMap (Spec.preimage (x ≫ p ≫ s)).hom := (Spec.map_preimage _).symm
  exact secCoord_of_loc (box_killed H hP hx hl).1 hl
end GlobalTheory.SegreCoord
