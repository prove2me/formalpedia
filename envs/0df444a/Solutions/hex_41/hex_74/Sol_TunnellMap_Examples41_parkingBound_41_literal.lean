-- Prove2me | solution 1 for TunnellMap.Examples41.parkingBound_41_literal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:36:59.589158+00:00
-- url     : https://prove2.me/submissions/14b444be-984d-40ef-b072-b9bd69bc297c

import Definitions.hex_f9.hex_71.Def_TunnellMap_N41Trace
import Definitions.hex_7a.hex_49.Def_TunnellMap_N41Matching
import Theorems.hex_c0.hex_24.Thm_TunnellMap_Examples41_parkingTotal_41
import Theorems.hex_41.hex_fe.Thm_TunnellMap_Examples41_sourceRosterExec_41


set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA BlockGen
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000
namespace TunnellMap.Examples41
theorem _root_.solution :
    ((sourceRosterExec 41).map proposalCount41).sum = 6 ∧
      (sourceRosterExec 41).length * ((sourceRosterExec 41).length + 1) / 2 = 10 ∧
      (6 : ℕ) ≤ 10 := by
  refine ⟨parkingTotal_41, ?_, by norm_num⟩
  rw [sourceRosterExec_41]
  rfl
end TunnellMap.Examples41
