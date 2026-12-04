-- Prove2me | solution 1 for GlobalTheory.MorAlgTower.final_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:28:28.780878+00:00
-- url     : https://prove2.me/submissions/d82f5abf-21b5-44dd-b53a-d2c9cb563ae4

import Mathlib
import Definitions.hex_d5.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsHomAlgebraisingThickeningsProjectiveStatement
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_a5.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsHomAlgebraisationOfReductionTower

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.MorAlgTower
namespace GlobalTheory.MorAlgTower
theorem _root_.solution {C : Type*} [Category C] {Y B S T Z : C} {p : B ⟶ T} {t : S ⟶ T}
    [HasPullback p t] {b : Y ⟶ B} {y : Y ⟶ S} (hb : IsPullback b y p t) {c : Y ⟶ Z} {g : B ⟶ Z}
    (hg : pullback.fst p t ≫ g = hb.isoPullback.inv ≫ c) : b ≫ g = c := by
  have h := hb.isoPullback_hom_fst
  calc b ≫ g = (hb.isoPullback.hom ≫ pullback.fst p t) ≫ g := by rw [h]
    _ = c := by rw [Category.assoc, hg, Iso.hom_inv_id_assoc]
end GlobalTheory.MorAlgTower
