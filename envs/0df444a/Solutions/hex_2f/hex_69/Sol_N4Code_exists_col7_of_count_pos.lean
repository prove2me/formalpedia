-- Prove2me | solution 1 for N4Code.exists_col7_of_count_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:09:58.213135+00:00
-- url     : https://prove2.me/submissions/72fb5f24-86dd-4260-9614-778965aa6d72

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_ab.hex_cc.Thm_N4Code_colVal_eq_seven_iff_col7
import Theorems.hex_5e.hex_82.Thm_N4Code_count_pos_iff_exists


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (h : 1 ≤ count C 7) :
    ∃ t : Fin n, C t = col7 := by
  rcases (count_pos_iff_exists C 7).mp (by omega : count C 7 > 0) with ⟨t, ht⟩
  exact ⟨t, (colVal_eq_seven_iff_col7 (C t)).mp ht⟩
end N4Code
