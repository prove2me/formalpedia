-- Prove2me | solution 1 for GlobalTheory.Fc.LgModel.largeBaseProperty_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:05:33.103295+00:00
-- url     : https://prove2.me/submissions/c181e81e-2c8c-4fa9-8472-898c18ded555

import Mathlib
import Definitions.hex_b5.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_EventuallyAllScaleContextsAndOfBoth
import Definitions.hex_a6.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotBaseCondFalse
import Definitions.hex_7a.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_NotLargeBaseConditionDisjoint
import Theorems.hex_04.hex_51.Thm_GlobalTheory_Fc_LgModel_ev_all
import Theorems.hex_89.hex_f2.Thm_GlobalTheory_Mem_Top_GroupRetwisting_lg_all


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Fc GlobalTheory.Fc.LgModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits Formalism.L2.Host Formalism.L2.GlobalTheoryTheory GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top NumberField
variable {KP : ∀ B : Base, Fr B.toPre → Prop} {Q Q' R : V4.Slot} {Bd : BdT} {Lk : LkT Bd}
namespace GlobalTheory.Fc.LgModel
theorem _root_.solution : LargeBaseCondition KP Q fun K X f T c => KP X.B f ∧ Q K X f T c :=
  ev_all fun K => GroupRetwisting.lg_all K fun _ _ _ _ k _ _ _ _ _ _ _ q => ⟨k, q⟩
end GlobalTheory.Fc.LgModel
