-- Prove2me | solution 1 for N4Code.isLinear_linearCode
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:35:13.828565+00:00
-- url     : https://prove2.me/submissions/8c93ee7b-8c8d-4bc7-8207-b0db56318177

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_43.hex_41.Thm_N4Code_colVal_col3
import Theorems.hex_a7.hex_bd.Thm_N4Code_colVal_col5
import Theorems.hex_81.hex_6e.Thm_N4Code_colVal_col6
import Theorems.hex_43.hex_c4.Thm_N4Code_linear_count_3
import Theorems.hex_88.hex_c2.Thm_N4Code_linear_count_5

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) :
    IsLinear (linearCode a b c) := by
  constructor
  · intro t
    by_cases h1 : t.val < a <;> by_cases h2 : t.val < a + b <;>
      simp [linearCode, h1, h2, colVal_col3, colVal_col5, colVal_col6]
  · left
    constructor
    · simpa [linear_count_3] using ha
    · simpa [linear_count_5] using hb
end N4Code
