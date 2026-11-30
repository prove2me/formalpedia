-- Prove2me | solution 1 for GlobalTheory.CubCompare.charV_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:11:39.802449+00:00
-- url     : https://prove2.me/submissions/e5dbeb57-1ac9-410c-a8aa-5400b382ca1a

import Mathlib
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_ee.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_CubicalSymmetricTriv
import Definitions.hex_d1.hex_14.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsAffineWeightUnits
import Definitions.hex_18.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueRigMulRight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.UU GlobalTheory.IndefiniteRowSideFullHecke.CubicalSymmetricTriv
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CubCompare
variable {S S' : Scheme.{0}}
variable {X : Type} [AddCommGroup X] {G : Over S} [GrpObj G]
namespace GlobalTheory.CubCompare
theorem _root_.solution (χ : X) {T : Over S} (z : T.left) (t : T ⟶ splitTorus S X) : charV (-χ) z t = (charV χ z t)⁻¹ := by
  have n : chV t (-χ) = (chV t χ)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← chV_add, neg_add_cancel, chV_zero])
  rw [charV, charV, gm_charUnit, gm_charUnit, n, map_inv]
end GlobalTheory.CubCompare
