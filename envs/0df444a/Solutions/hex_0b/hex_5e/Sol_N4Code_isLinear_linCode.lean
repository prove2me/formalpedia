-- Prove2me | solution 1 for N4Code.isLinear_linCode
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:35:50.426019+00:00
-- url     : https://prove2.me/submissions/e996d65a-0499-427b-925f-849890aa9a13

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_2c.hex_98.Thm_N4Code_isLinear_linearCode

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {n a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hsum : a + b + c = n) :
    IsLinear (linCode a b c hsum) := by
  cases hsum
  simpa [linCode] using (isLinear_linearCode ha hb)
end N4Code
