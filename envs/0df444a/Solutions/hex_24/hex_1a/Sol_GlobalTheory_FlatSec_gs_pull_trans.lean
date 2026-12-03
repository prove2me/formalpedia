-- Prove2me | solution 1 for GlobalTheory.FlatSec.gs_pull_trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:10:12.034338+00:00
-- url     : https://prove2.me/submissions/17cf5978-83d8-4f03-954e-330e519c6252

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
import Definitions.hex_f9.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqBasicOpen
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_51.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsEquivOfIsPushout
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.FlatSec
variable {R R' : Type} [CommRing R] [CommRing R'] {X X' Z : Scheme.{0}}
namespace GlobalTheory.FlatSec
theorem _root_.solution {M : LB X} {π : X' ⟶ X} (σ : LB.Sec (M.pull π)) (z : X') {k l : M.ι} (hk : π z ∈ M.U k)
    (hl : π z ∈ M.U l) : gs (𝟙 X') z _ (σ.f (fun _ => k)) =
      (gm π z (M.U k ⊓ M.U l) (M.g k l)).val * gs (𝟙 X') z _ (σ.f (fun _ => l)) := by
  refine (sec_trans σ (𝟙 X') z (j := fun _ => k) (j' := fun _ => l) (Set.mem_iInter.2 fun _ => hk)
    (Set.mem_iInter.2 fun _ => hl)).trans ?_
  rw [trF, Fintype.prod_unique, zpow_one, Category.id_comp]
  rfl
end GlobalTheory.FlatSec
