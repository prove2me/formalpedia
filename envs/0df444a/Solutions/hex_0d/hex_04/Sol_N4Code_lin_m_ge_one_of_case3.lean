-- Prove2me | solution 1 for N4Code.lin_m_ge_one_of_case3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:42:01.320858+00:00
-- url     : https://prove2.me/submissions/8027d6e7-8f49-4721-acd8-faae5bb89e71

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
theorem _root_.solution {n3 n5 n6 m : ℕ} (hgt : n5 + 1 < n3)
    (hm : n3 + n6 = 2 * m + 1) : 1 ≤ m := by
  have hn3ge : 2 ≤ n3 := by omega
  have h36 : 2 ≤ n3 + n6 := by omega
  omega
end N4Code
