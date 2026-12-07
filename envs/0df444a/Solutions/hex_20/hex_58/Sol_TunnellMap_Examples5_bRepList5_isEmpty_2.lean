-- Prove2me | solution 2 for TunnellMap.Examples5.bRepList5_isEmpty
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:13:57.452752+00:00
-- url     : https://prove2.me/submissions/8471ec70-fe78-4e16-ada1-6e2d820145b2

import Definitions.hex_7a.hex_b4.Def_TunnellMap_FallbackFreeMap
import Definitions.hex_33.hex_c8.Def_TunnellMap_ComputableCounting
import Definitions.hex_e3.hex_8d.Def_TunnellMap_Examples5
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples5
theorem solution : (bRepList 5).isEmpty = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
