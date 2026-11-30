-- Prove2me | solution 1 for Kisage.theorem2_structure_non_destruction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:33:02.324811+00:00
-- url     : https://prove2.me/submissions/94ac1c05-b8d0-4177-9dd2-6bbc48701ef3

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
import Theorems.hex_2f.hex_f4.Thm_Kisage_buildEnvOp_none_of_not_set_or_delete
import Theorems.hex_35.hex_56.Thm_Kisage_classifyPath_protected_not_env_action

set_option autoImplicit true
open Kisage
namespace Kisage
theorem _root_.solution
    (inp : PathInput) (mode : Mode)
    (hProt : isProtectedStructure inp.obs inp.anc = true) :
    (planPath inp mode).envOp = none := by
  have ⟨hNotSet, hNotDel⟩ := classifyPath_protected_not_env_action
    inp.actor inp.declared inp.obs inp.anc
    (pureRecoverPath inp.actor inp.owner inp.obs inp.anc inp.granted).virtualOwner
    inp.overlap
    (inp.hasUnresolvedSelfPending || (pureRecoverPath inp.actor inp.owner inp.obs inp.anc inp.granted).unresolved)
    hProt
  exact buildEnvOp_none_of_not_set_or_delete
    inp.path (planPath inp mode).decision (planPath inp mode).action
    inp.declared (planPath inp mode).recovery.virtualOwner inp.obs hNotSet hNotDel
end Kisage
