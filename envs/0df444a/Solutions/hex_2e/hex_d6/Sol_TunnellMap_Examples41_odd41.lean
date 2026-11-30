-- Prove2me | solution 1 for TunnellMap.Examples41.odd41
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:31:07.461387+00:00
-- url     : https://prove2.me/submissions/44f1ca7a-bf92-4735-893b-55c807deb400

import Definitions.hex_42.hex_f7.Def_TunnellMap_KernelFullMap
import Definitions.hex_da.hex_a8.Def_TunnellMap_N41Representations
import Definitions.hex_2d.hex_66.Def_TunnellMap_N41Preferences

set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA BlockGen OrderedGenerator
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000
namespace TunnellMap.Examples41
theorem _root_.solution : Odd (41 : ℤ) := ⟨20, by norm_num⟩
end TunnellMap.Examples41
