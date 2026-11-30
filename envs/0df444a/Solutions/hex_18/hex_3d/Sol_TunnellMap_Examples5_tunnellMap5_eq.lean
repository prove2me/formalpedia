-- Prove2me | solution 1 for TunnellMap.Examples5.tunnellMap5_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:12:19.091207+00:00
-- url     : https://prove2.me/submissions/bc789d32-c24f-4b4f-a54b-e185a30f9fe8

import Definitions.hex_7a.hex_b4.Def_TunnellMap_FallbackFreeMap
import Definitions.hex_33.hex_c8.Def_TunnellMap_ComputableCounting
import Definitions.hex_e3.hex_8d.Def_TunnellMap_Examples5
import Theorems.hex_57.hex_ce.Thm_TunnellMap_paperTunnellMapTotal_eq


set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples5
namespace TunnellMap.Examples5
theorem _root_.solution (p : BRep 5) :
    tunnellMap5 p =
      paperTunnellMap odd5 pos5 (fintype_balance_of_nat_card balance5) p :=
  paperTunnellMapTotal_eq odd5 pos5 squarefree5 balance5 p
end TunnellMap.Examples5
