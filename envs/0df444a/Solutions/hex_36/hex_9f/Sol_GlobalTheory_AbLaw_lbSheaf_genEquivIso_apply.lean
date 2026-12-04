-- Prove2me | solution 1 for GlobalTheory.AbLaw.lbSheaf.genEquivIso_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:44:13.40215+00:00
-- url     : https://prove2.me/submissions/f8848bda-370d-4a70-bf0e-4dc95d779c9e

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Definitions.hex_5f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_BijectiveToPushforwardComp
import Definitions.hex_cc.hex_23.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TwistingSheafQuasicoherentLocallyFree
import Definitions.hex_e3.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsIsLocallyFreeDataUnique
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
noncomputable section
open GlobalTheory GlobalTheory.AbLaw
open GlobalTheory.LB
variable {X X' : Scheme.{0}}
open GlobalTheory.AbLaw.lbSheaf
variable {M M' : LB X} {V W : X.Opens}
namespace GlobalTheory.AbLaw.lbSheaf
theorem _root_.solution (hM : M.IsLB) (hM' : M'.IsLB)
    (w : {w : LB.Gen (LB.div M' M) // w.IsGen}) :
    genEquivIso hM hM' w = isoOfGen hM hM' w.1 w.2 := rfl
end GlobalTheory.AbLaw.lbSheaf
