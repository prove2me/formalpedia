-- Prove2me | solution 1 for GlobalTheory.HomExtExamples.homExtSt_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:51:59.11516+00:00
-- url     : https://prove2.me/submissions/e81fa775-4f8d-4b54-9778-c55b7a082c55

import Mathlib
import Definitions.hex_41.hex_56.Def_Development_AbelianVarietyTheory_BlockTheory_AbelianSchemeLaw_HomExtendsOverDVR
import Definitions.hex_08.hex_af.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SemiAbelianHomExtendsUniquelyOverDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_4c.hex_d2.Def_Development_AbelianVarietyTheory_Counterexamples_AbelianLawCounterexamples_HomExtendsOverDVRHolds
import Theorems.hex_f5.hex_71.Thm_GlobalTheory_HomExtExamples_homExtendsOverDVR_holds
import Theorems.hex_82.hex_f1.Thm_GlobalTheory_HomExtExamples_homExtendsOverDVR_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory GlobalTheory.HomExtExamples
namespace GlobalTheory.HomExtExamples
theorem _root_.solution : GlobalTheory.LN.HomExtSt := homExtendsOverDVR_iff.1 homExtendsOverDVR_holds
end GlobalTheory.HomExtExamples
