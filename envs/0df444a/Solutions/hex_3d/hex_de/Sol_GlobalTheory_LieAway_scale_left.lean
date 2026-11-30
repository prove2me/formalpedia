-- Prove2me | solution 1 for GlobalTheory.LieAway.scale_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:30:30.781135+00:00
-- url     : https://prove2.me/submissions/82a38113-33ba-4d2d-9ba0-2f993820152d

import Mathlib
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_11.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushRProdPtsResP
import Definitions.hex_7f.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTangentIffTanS
import Theorems.hex_60.hex_c7.Thm_GlobalTheory_LieAway_scaleS_toRingHom
import Theorems.hex_d3.hex_a8.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieAway
variable {R : Type} [CommRing R]
variable {G : Over (Sp R)} [GrpObj G]
namespace GlobalTheory.LieAway
theorem _root_.solution (c : R) (v : epsR R ⟶ G) :
    Geo.Tor.spMap (epsScaleR c) ≫ v.left = (Chart.spMap (Chart.scaleS (S := R) c) ≫ v).left := by
  rw [Over.comp_left, Chart.spMap_left, ← scaleS_toRingHom]
end GlobalTheory.LieAway
