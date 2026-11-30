-- Prove2me | solution 1 for N4Code.colVal_swapRows02_of_le7
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:27:46.405236+00:00
-- url     : https://prove2.me/submissions/19aae919-9297-46bc-bd80-cf6f2dc684fb

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution (v : ℕ) (hv : v ≤ 7) :
    colVal (rowPermute swap02
      (if 7 < colVal (rowPermute swap02 (colOfNat v)) then flipCol (colOfNat v)
        else colOfNat v)) = swapVal02 v := by
  interval_cases v <;> decide
end N4Code
