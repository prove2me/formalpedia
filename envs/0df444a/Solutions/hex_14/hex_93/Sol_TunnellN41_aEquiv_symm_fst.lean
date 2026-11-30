-- Prove2me | solution 1 for TunnellN41.aEquiv_symm_fst
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:10:23.783316+00:00
-- url     : https://prove2.me/submissions/5861de3b-c8d5-4e60-8895-f25b516151ae

import Definitions.hex_67.hex_36.Def_TunnellMap_N41TotalMap
import Definitions.hex_9e.hex_03.Def_Palomar_EntryB_Solution

set_option autoImplicit true
open TunnellN41
open TunnellMap TunnellMap.Examples41
namespace TunnellN41
theorem _root_.solution {n : ℤ} (Y : TunnellMap.ARep n) :
    ((aEquiv n).symm Y).1 = (Y.1.x, Y.1.y, Y.1.z) := rfl
end TunnellN41
