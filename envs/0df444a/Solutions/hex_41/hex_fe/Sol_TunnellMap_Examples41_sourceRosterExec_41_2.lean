-- Prove2me | solution 2 for TunnellMap.Examples41.sourceRosterExec_41
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T00:46:57.101648+00:00
-- url     : https://prove2.me/submissions/85e8b517-f387-44a2-8bee-d15bf9ed7387

import Definitions.hex_33.hex_c8.Def_TunnellMap_ComputableCounting
import Definitions.hex_a3.hex_a5.Def_TunnellMap_Examples41Deterministic
import Definitions.hex_da.hex_a8.Def_TunnellMap_N41Representations
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000
theorem solution : sourceRosterExec 41 = [s1, s2, s3, s4] := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
