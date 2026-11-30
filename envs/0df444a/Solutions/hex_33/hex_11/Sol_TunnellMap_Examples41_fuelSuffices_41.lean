-- Prove2me | solution 1 for TunnellMap.Examples41.fuelSuffices_41
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:39:29.775139+00:00
-- url     : https://prove2.me/submissions/758056f9-9f0e-43f1-91a5-ca925401a121

import Definitions.hex_0e.hex_46.Def_TunnellMap_RecordTrace
import Definitions.hex_2d.hex_66.Def_TunnellMap_N41Preferences
import Definitions.hex_f9.hex_71.Def_TunnellMap_N41Trace

set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA BlockGen
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000
namespace TunnellMap.Examples41
theorem _root_.solution : RecordDA.FuelSuffices squarefree41 8 := by
  show (stepK framesK41 (runK framesK41 8 init41)).isNone = true
  decide +kernel
end TunnellMap.Examples41
