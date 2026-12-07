-- Prove2me | solution 2 for TunnellN41.aEquiv_symm_fst
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:53:56.082358+00:00
-- url     : https://prove2.me/submissions/602beb00-a974-4d4b-b72a-104ced1a2e47

import Definitions.hex_67.hex_36.Def_TunnellMap_N41TotalMap
import Definitions.hex_9e.hex_03.Def_Palomar_EntryB_Solution
set_option autoImplicit true
open TunnellN41
open TunnellMap TunnellMap.Examples41
theorem solution {n : ℤ} (Y : TunnellMap.ARep n) :
    ((aEquiv n).symm Y).1 = (Y.1.x, Y.1.y, Y.1.z) := by 
  rfl
