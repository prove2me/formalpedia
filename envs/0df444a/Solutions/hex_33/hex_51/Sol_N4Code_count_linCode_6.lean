-- Prove2me | solution 1 for N4Code.count_linCode_6
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:34:43.004747+00:00
-- url     : https://prove2.me/submissions/e3cf86a3-4858-4604-8c89-bc8a3392a277

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_a9.hex_00.Thm_N4Code_linear_count_6

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {n a b c : ℕ} (hsum : a + b + c = n) :
    count (linCode a b c hsum) 6 = c := by
  cases hsum
  simpa [linCode] using (linear_count_6 (n3 := a) (n5 := b) (n6 := c))
end N4Code
