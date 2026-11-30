-- Prove2me | solution 1 for GlobalTheory.AbDual.trL_fst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:41:57.344104+00:00
-- url     : https://prove2.me/submissions/81c0a782-5385-49b5-af35-e4126161a693

import Mathlib
import Definitions.hex_15.hex_fd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsAdditiveOfUniversal_4912411629687fdc
import Definitions.hex_b1.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftLeftFst
import Theorems.hex_13.hex_81.Thm_GlobalTheory_AbDual_lift_left_fst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [reassoc] GlobalTheory.AbDual.lift_left_fst

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbDual
variable {S S' : Scheme.{0}} {b : S' ⟶ S}
variable {G : Over S} [GrpObj G] {G' : Over S'} [GrpObj G'] {φ : G'.left ⟶ G.left}
namespace GlobalTheory.AbDual
theorem _root_.solution (hφ : IsGrpPullback G' G b φ) (T : Over S') :
    (trL hφ T).left ≫ (fst T G').left = (fst (Over.mk (T.hom ≫ b)) G).left :=
  lift_left_fst _ _
end GlobalTheory.AbDual
