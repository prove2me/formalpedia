-- Prove2me | solution 1 for GlobalTheory.DualCon.Rep.of_isDual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:08:13.291832+00:00
-- url     : https://prove2.me/submissions/1e563c51-37a9-41c4-95d4-ea003bb4b268

import Mathlib
import Definitions.hex_15.hex_fd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsAdditiveOfUniversal_4912411629687fdc
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DualCon
variable {S : Scheme.{0}} (A : Over S)
variable [GrpObj A]
variable {A}
namespace GlobalTheory.DualCon
namespace Rep
theorem _root_.solution {B : Over S} [GrpObj B] {P : LB (A ⊗ B).left} (h : IsDual A B P) : Rep A (toUnit B) P where
  fam := ⟨h.isLB, h.additive⟩
  univ T t N hN := by
    obtain ⟨x, hx, hu⟩ := h.univ T N hN.isLB hN.add
    exact ⟨x, ⟨toUnit_unique _ _, hx⟩, fun y hy ↦ hu y hy.2⟩
end Rep
end GlobalTheory.DualCon
