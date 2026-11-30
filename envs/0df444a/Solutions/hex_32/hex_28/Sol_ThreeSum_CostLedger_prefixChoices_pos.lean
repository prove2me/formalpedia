-- Prove2me | solution 1 for ThreeSum.CostLedger.prefixChoices_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T08:21:50.263464+00:00
-- url     : https://prove2.me/submissions/923701ab-3cf3-4efc-bcab-6c5b8a92db4d

import Definitions.hex_e4.hex_a2.Def_Submission_ThreeSum_Switch
import Mathlib.Tactic.LinearCombination
import Definitions.hex_68.hex_69.Def_Submission_ThreeSum_CostLedger
import Theorems.hex_61.hex_0f.Thm_ThreeSum_CostLedger_microOutputs_pos
import Theorems.hex_7e.hex_dc.Thm_ThreeSum_CostLedger_microPartitions_pos

set_option autoImplicit false
open ThreeSum ThreeSum.CostLedger
open Filter Set Real ThreeSum.Parameters ThreeSum.Scales ThreeSum.Switch
open scoped Topology BigOperators
set_option maxHeartbeats 400000
namespace ThreeSum.CostLedger
theorem _root_.solution (n j : ℕ) : 0 < prefixChoices n j :=
  Nat.pow_pos (Nat.mul_pos (microOutputs_pos n) (microPartitions_pos n))
end ThreeSum.CostLedger
