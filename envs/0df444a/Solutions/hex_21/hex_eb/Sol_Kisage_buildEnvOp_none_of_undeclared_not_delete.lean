-- Prove2me | solution 1 for Kisage.buildEnvOp_none_of_undeclared_not_delete
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T21:21:13.916513+00:00
-- url     : https://prove2.me/submissions/c37cb29e-ee90-4901-a067-debdba8b268f

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems

set_option autoImplicit true
open Kisage
namespace Kisage
theorem _root_.solution
    (path : PathID) (dec : DecisionKind) (act : ActionKind)
    (virtualOwner : Option OwnerEntry) (obs : Observed)
    (hNotDel : act ≠ .deleteLeaf) :
    buildEnvOp path dec act none virtualOwner obs = none := by
  cases dec <;> cases act <;> cases virtualOwner <;> cases obs <;> simp_all [buildEnvOp]
end Kisage
