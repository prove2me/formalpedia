-- Prove2me | solution 1 for N4Code.lin_m_le_n_of_case3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:42:05.756908+00:00
-- url     : https://prove2.me/submissions/50f8c3fe-a0d0-43f2-ab0a-c692f2c94522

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
theorem _root_.solution {n3 n5 n6 m : ℕ} (hm : n3 + n6 = 2 * m + 1) :
    m ≤ n3 + n5 + n6 := by
  have h1 : 2 * m + 1 ≤ n3 + n5 + n6 := by omega
  omega
end N4Code
