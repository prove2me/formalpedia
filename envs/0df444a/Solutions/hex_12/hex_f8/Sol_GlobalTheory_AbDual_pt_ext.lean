-- Prove2me | solution 1 for GlobalTheory.AbDual.pt_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:31:36.207214+00:00
-- url     : https://prove2.me/submissions/70ebe047-b61a-4faa-b5c3-f744c53e71d5

import Mathlib
import Definitions.hex_15.hex_fd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsAdditiveOfUniversal_4912411629687fdc
import Definitions.hex_b1.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftLeftFst
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
theorem _root_.solution (hφ : IsGrpPullback G' G b φ) {Y : Over S'} {x y : Y ⟶ G'} (e : x.left ≫ φ = y.left ≫ φ) :
    x = y :=
  Over.OverMorphism.ext (hφ.1.hom_ext e (by rw [Over.w x, Over.w y]))
end GlobalTheory.AbDual
