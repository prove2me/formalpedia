-- Prove2me | solution 1 for Kisage.theorem10_cross_mode_anomaly_isolation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:45:32.156617+00:00
-- url     : https://prove2.me/submissions/4678f8a0-94b1-424f-90f1-371991292f26

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems

set_option autoImplicit true
open Kisage
namespace Kisage
theorem _root_.solution :
    (selectMode .retiredCreatedAnomaly .apply).1 = .deferred ∧
    (selectMode .retiredCreatedAnomaly .prune).1 = .blocker ∧
    (selectMode .retiredCreatedPrunable .apply).1 = .deferred ∧
    (selectMode .retiredCreatedPrunable .prune).1 = .candidate ∧
    (selectMode .declaredConflict .apply).1 = .blocker ∧
    (selectMode .declaredConflict .prune).1 = .deferred ∧
    (selectMode .retiredModifiedUnknown .apply).1 = .blocker ∧
    (selectMode .retiredModifiedUnknown .prune).1 = .deferred ∧
    (selectMode .migrationRequired .apply).1 = .blocker ∧
    (selectMode .migrationRequired .prune).1 = .blocker ∧
    (selectMode .unresolvedPending .apply).1 = .blocker ∧
    (selectMode .unresolvedPending .prune).1 = .blocker := by
  decide
end Kisage
