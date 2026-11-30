-- Prove2me | solution 1 for Kisage.theorem8_all_or_nothing_gate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:44:43.789201+00:00
-- url     : https://prove2.me/submissions/7a5dbf11-dbc5-466e-b0d2-fb305ab63361

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems

set_option autoImplicit true
open Kisage
namespace Kisage
theorem _root_.solution
    (plans : List PathPlan) (unresolvedRecovery quarantined : Bool)
    (hBlock : (unresolvedRecovery || quarantined || plans.any (fun p => isBlockingDecision p.decision || p.recovery.unresolved)) = true) :
    let g := gateBatch plans unresolvedRecovery quarantined
    g.blocked = true ∧ g.envChanges = [] ∧ g.metadataCandidates = [] ∧ g.ownershipUpdates = [] := by
  unfold gateBatch
  simp [hBlock]
end Kisage
