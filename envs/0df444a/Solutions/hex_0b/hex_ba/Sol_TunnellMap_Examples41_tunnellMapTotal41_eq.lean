-- Prove2me | solution 1 for TunnellMap.Examples41.tunnellMapTotal41_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:03:32.654343+00:00
-- url     : https://prove2.me/submissions/54a64564-751d-4013-8e57-c0f5d48a71e1

import Definitions.hex_e2.hex_22.Def_TunnellMap_N41Fibres
import Definitions.hex_7a.hex_b4.Def_TunnellMap_FallbackFreeMap
import Definitions.hex_67.hex_36.Def_TunnellMap_N41TotalMap
import Theorems.hex_2e.hex_d6.Thm_TunnellMap_Examples41_odd41
import Theorems.hex_77.hex_18.Thm_TunnellMap_paperTunnellMapTotal_eq_exec


set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA
namespace TunnellMap.Examples41
theorem _root_.solution (p : BRep 41) :
    tunnellMapTotal41 p = paperTunnellMapExec pos41 squarefree41 t1 p :=
  paperTunnellMapTotal_eq_exec odd41 pos41 squarefree41 natBalance_41 t1 p
end TunnellMap.Examples41
