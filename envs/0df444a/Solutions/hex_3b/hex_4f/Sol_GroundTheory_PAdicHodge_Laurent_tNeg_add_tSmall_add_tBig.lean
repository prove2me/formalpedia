-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.tNeg_add_tSmall_add_tBig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:45:27.866037+00:00
-- url     : https://prove2.me/submissions/fa21ceb1-b17a-4260-89b5-fb9fe2434a60

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_25.hex_5a.Def_GroundTheory_PAdicHodge_RobbaUnitApprox
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
namespace GroundTheory.PAdicHodge.Laurent
theorem _root_.solution (t : ℤ → K) : tNeg t + tSmall t + tBig t = t := by
  funext n
  simp only [tNeg, tSmall, tBig, trunc, Pi.add_apply, Set.indicator_apply, Set.mem_Iio,
    Set.mem_setOf_eq]
  by_cases h0 : n < 0
  · simp [h0, not_le.2 h0]
  · have h0' : 0 ≤ n := not_lt.1 h0
    by_cases h1 : ‖t n‖ ≤ 1
    · simp [h0, h0', h1, not_lt.2 h1]
    · simp [h0, h0', h1, not_le.1 h1]
end GroundTheory.PAdicHodge.Laurent
