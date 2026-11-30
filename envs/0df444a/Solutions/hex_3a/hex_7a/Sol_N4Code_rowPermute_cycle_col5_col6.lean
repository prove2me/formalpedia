-- Prove2me | solution 1 for N4Code.rowPermute_cycle_col5_col6
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:45:01.562131+00:00
-- url     : https://prove2.me/submissions/c97a24dd-11f5-447b-ae29-d43332b447c6

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution :
    rowPermute ((Equiv.swap (1 : Fin 4) (3 : Fin 4)).trans (Equiv.swap (1 : Fin 4) (2 : Fin 4))) col5 = col6 := by
  decide
end N4Code
