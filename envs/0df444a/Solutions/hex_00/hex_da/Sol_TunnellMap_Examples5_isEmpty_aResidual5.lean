-- Prove2me | solution 1 for TunnellMap.Examples5.isEmpty_aResidual5
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:11:39.796064+00:00
-- url     : https://prove2.me/submissions/b7faf3f7-7cf9-4a6d-bbbd-27965e9628e3

import Definitions.hex_7a.hex_b4.Def_TunnellMap_FallbackFreeMap
import Definitions.hex_33.hex_c8.Def_TunnellMap_ComputableCounting
import Definitions.hex_e3.hex_8d.Def_TunnellMap_Examples5

set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples5
namespace TunnellMap.Examples5
theorem _root_.solution : IsEmpty (AResidual 5) :=
  ⟨fun t => isEmpty_aRep5.elim t.1⟩
end TunnellMap.Examples5
