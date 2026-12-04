-- Prove2me | solution 1 for GlobalTheory.UU.KModel.inK_lbPow_iff_pow_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T17:47:30.311682+00:00
-- url     : https://prove2.me/submissions/251e1f1a-a58c-42ff-b509-02354f9d2fb0

import Mathlib
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_8f.hex_9c.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_NoUnifOfZeroMatrix
import Definitions.hex_24.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_InKLbPowIffPowEqOne
import Theorems.hex_fe.hex_1c.Thm_GlobalTheory_UU_KModel_inK_lbPow_iff
import Theorems.hex_27.hex_6f.Thm_GlobalTheory_KerPow_locGen_iff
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.UU GlobalTheory.UU.KModel
variable {S : Scheme.{0}} {B : Over S} [GrpObj B] {L : LB B.left} {T : Over S}
namespace GlobalTheory.UU.KModel
theorem _root_.solution (h : KerPowSt) [IsLocallyNoetherian S] (P : PolAV S) {N : ℕ} (hN : 1 ≤ N)
    (x : T ⟶ P.A) : InK P.A (lbPow P.L N) x ↔ x ^ N = 1 :=
  (inK_lbPow_iff P.isLB x N).trans ((KerPow.locGen_iff _ _ _).symm.trans (h S P N hN T x))
end GlobalTheory.UU.KModel
