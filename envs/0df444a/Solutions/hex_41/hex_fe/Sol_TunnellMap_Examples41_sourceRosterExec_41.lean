-- Prove2me | solution 1 for TunnellMap.Examples41.sourceRosterExec_41
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:23:55.961491+00:00
-- url     : https://prove2.me/submissions/dacf11f9-06b9-4bd4-a077-475e31d48f8f

import Definitions.hex_33.hex_c8.Def_TunnellMap_ComputableCounting
import Definitions.hex_a3.hex_a5.Def_TunnellMap_Examples41Deterministic
import Definitions.hex_da.hex_a8.Def_TunnellMap_N41Representations

set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000
namespace TunnellMap.Examples41
theorem _root_.solution : sourceRosterExec 41 = [s1, s2, s3, s4] := by
  decide +kernel
end TunnellMap.Examples41
