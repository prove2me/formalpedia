-- Prove2me | solution 2 for GroundTheory.PAdicHodge.Laurent.weight_rev
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:21:51.0977+00:00
-- url     : https://prove2.me/submissions/0dcd5e4f-136c-4b31-9aca-59c609de1839

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_84.hex_ea.Def_GroundTheory_PAdicHodge_RobbaDivision
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
variable {a b : ℤ → K} {ρ : ℝ}
theorem solution (hρ : 0 < ρ) (n : ℤ) : ‖rev a n‖ * ρ⁻¹ ^ n = ‖a (-n)‖ * ρ ^ (-n) := by 
  simp [rev, inv_zpow, zpow_neg]
