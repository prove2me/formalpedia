-- Prove2me | solution 1 for GlobalTheory.Fc.pick_isSel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T14:45:31.866327+00:00
-- url     : https://prove2.me/submissions/ffce0ce0-9c70-4ecb-824f-1abc6a96fcb5

import Mathlib
import Definitions.hex_86.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RationalRootsDef
import Definitions.hex_30.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FamilyClassSevenDutiesAndStableLattices
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_87.hex_10.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_Scales
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
import Theorems.hex_38.hex_72.Thm_GlobalTheory_Fc_familyClassWithFurtherProperties_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Fc
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top
variable {Bd : BdT} (Q : V4.Slot) (Lk : LkT Bd)
namespace GlobalTheory.Fc
theorem _root_.solution (E : Par → BdP Bd) : IsSel Q Lk E (cls Q Lk E) (pick Q Lk E) := fun Fm hc =>
  ⟨Classical.choose hc, (Classical.choose_spec hc).1, familyClassWithFurtherProperties_mono (fun _ _ _ => trivial) Fm (Classical.choose_spec hc).2,
    fun x hx i => Classical.choose_spec (cls_at Q Lk Fm hc x hx i)⟩
end GlobalTheory.Fc
