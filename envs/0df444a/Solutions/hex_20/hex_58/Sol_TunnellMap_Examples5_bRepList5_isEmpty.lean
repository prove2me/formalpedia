-- Prove2me | solution 1 for TunnellMap.Examples5.bRepList5_isEmpty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:13:18.880241+00:00
-- url     : https://prove2.me/submissions/7aad5daf-927f-46b9-a5c1-360934704040

import Definitions.hex_7a.hex_b4.Def_TunnellMap_FallbackFreeMap
import Definitions.hex_33.hex_c8.Def_TunnellMap_ComputableCounting
import Definitions.hex_e3.hex_8d.Def_TunnellMap_Examples5

set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples5
namespace TunnellMap.Examples5
theorem _root_.solution : (bRepList 5).isEmpty = true := by decide
end TunnellMap.Examples5
