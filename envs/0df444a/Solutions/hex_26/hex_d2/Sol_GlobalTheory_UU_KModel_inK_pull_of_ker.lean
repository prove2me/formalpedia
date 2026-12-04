-- Prove2me | solution 1 for GlobalTheory.UU.KModel.inK_pull_of_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T17:37:27.592204+00:00
-- url     : https://prove2.me/submissions/78ff7866-5d84-45f9-9ab4-595278a26ba5

import Mathlib
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_8f.hex_9c.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_NoUnifOfZeroMatrix
import Definitions.hex_24.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_InKLbPowIffPowEqOne
import Theorems.hex_22.hex_64.Thm_GlobalTheory_UU_KModel_inK_of_hom
import Theorems.hex_84.hex_fa.Thm_GlobalTheory_lbIso_self
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.UU GlobalTheory.UU.KModel
variable {S : Scheme.{0}} {B : Over S} [GrpObj B] {L : LB B.left} {T : Over S}
namespace GlobalTheory.UU.KModel
theorem _root_.solution {B' : Over S} [GrpObj B'] (F : B' ⟶ B) [IsMonHom F] (hL : L.IsLB) (x : T ⟶ B')
    (hx : x ≫ F = 1) : InK B' (L.pull F.left) x :=
  have h := DVR.linComb_isLB L hL (K := PUnit) (fun _ => F.left) (fun _ => 1)
  inK_of_hom F hL h (lbIso_self h) x (hx ▸ inK_one hL T)
end GlobalTheory.UU.KModel
