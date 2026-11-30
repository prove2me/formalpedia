-- Prove2me | solution 1 for N4Code.col356_val
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:49:37.12183+00:00
-- url     : https://prove2.me/submissions/a6649e55-b3aa-42e8-af9a-331d213d55a6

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
theorem _root_.solution (i : ℕ) (hi : i = 3 ∨ i = 5 ∨ i = 6) : colVal (col356 i) = i := by
  rcases hi with h3 | h5 | h6
  · subst i; decide
  · subst i; decide
  · subst i; decide
end N4Code
