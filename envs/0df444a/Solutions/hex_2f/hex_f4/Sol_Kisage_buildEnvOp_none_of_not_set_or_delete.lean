-- Prove2me | solution 1 for Kisage.buildEnvOp_none_of_not_set_or_delete
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T21:21:00.377115+00:00
-- url     : https://prove2.me/submissions/221251d6-eca8-4c18-8e24-88fb4c925da6

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems

set_option autoImplicit true
open Kisage
namespace Kisage
theorem _root_.solution
    (path : PathID) (dec : DecisionKind) (act : ActionKind)
    (declared : Option Value) (virtualOwner : Option OwnerEntry) (obs : Observed)
    (hNotSet : act ≠ .setLeaf) (hNotDel : act ≠ .deleteLeaf) :
    buildEnvOp path dec act declared virtualOwner obs = none := by
  cases dec <;> cases act <;> cases declared <;> cases virtualOwner <;> cases obs <;> simp_all [buildEnvOp]
end Kisage
