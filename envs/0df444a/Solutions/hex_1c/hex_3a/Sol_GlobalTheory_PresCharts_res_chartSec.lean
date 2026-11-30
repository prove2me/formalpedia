-- Prove2me | solution 1 for GlobalTheory.PresCharts.res_chartSec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:00:19.933935+00:00
-- url     : https://prove2.me/submissions/08a665c0-6d04-4cb7-99d8-e8b435e5040a

import Definitions.hex_e5.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasOpens
import Definitions.hex_71.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartsSquareZeroPresentedScheme
import Theorems.hex_1a.hex_76.Thm_GlobalTheory_PresCharts_appLE_congr
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_PresCharts_specMap_appLE_top
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5a.hex_f9.Thm_GlobalTheory_Retract_appLE_comp_appLE
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys GlobalTheory.Obs GlobalTheory.LBObs GlobalTheory.AbLaw GlobalTheory.AbDual GlobalTheory.CechPic
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PresCharts
variable {R R₀ : Type} [CommRing R] [CommRing R₀] {I : Ideal R} {π : R →+* R₀} {X₀ : Scheme.{0}}
  {s₀ : X₀ ⟶ Sp R₀} {S : Sys I π s₀} {X : Scheme.{0}} {s : X ⟶ Sp R} {i : X₀ ⟶ X}
namespace GlobalTheory.PresCharts
theorem _root_.solution (P : S.Presents s i) ⦃T T' : AffOp X₀⦄ (a : T ⟶ T') :
    X.presheaf.map (homOfLE (chartOpen_le P a)).op ≫ chartSec P T' =
      chartSec P T ≫ CommRingCat.ofHom (mp S.F a : S.F.obj T →+* S.F.obj T') := by
  have e1 : (⊤ : (Sp (S.F.obj T')).Opens) ≤ P.y T' ⁻¹ᵁ chartOpen P T :=
    (preimage_chartOpen P T').ge.trans (Scheme.Hom.preimage_mono _ (chartOpen_le P a))
  unfold chartSec
  rw [← Category.assoc, Scheme.Hom.map_appLE _ _ (homOfLE (chartOpen_le P a)).op]
  rw [appLE_congr (P.nat a).symm _ _ e1]
  rw [← Scheme.Hom.appLE_comp_appLE _ _ _ _ _ (preimage_chartOpen P T).ge le_top]
  rw [Category.assoc, Category.assoc]
  congr 1
  exact specMap_appLE_top _ _
end GlobalTheory.PresCharts
