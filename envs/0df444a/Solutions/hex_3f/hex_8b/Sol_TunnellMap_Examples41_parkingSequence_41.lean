-- Prove2me | solution 1 for TunnellMap.Examples41.parkingSequence_41
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:35:03.584209+00:00
-- url     : https://prove2.me/submissions/001c29a0-da4c-47e9-90fa-f30d3d78105f

import Definitions.hex_f9.hex_71.Def_TunnellMap_N41Trace
import Definitions.hex_7a.hex_49.Def_TunnellMap_N41Matching
import Theorems.hex_52.hex_47.Thm_TunnellMap_Examples41_proposalCounts_41

set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA BlockGen
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000
namespace TunnellMap.Examples41
theorem _root_.solution :
    List.insertionSort (· ≤ ·) ((sourceRosterExec 41).map proposalCount41) =
      [1, 1, 1, 3] := by
  rw [proposalCounts_41]
  decide
end TunnellMap.Examples41
