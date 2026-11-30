-- Prove2me | solution 1 for N4Code.count_swapRows02Code
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:28:47.675681+00:00
-- url     : https://prove2.me/submissions/c9c8a67d-1362-4a83-af0a-0008edafeec3

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_53.hex_6b.Thm_N4Code_swapVal02_idem
import Theorems.hex_16.hex_d2.Thm_N4Code_colVal_swapRows02Code
import Theorems.hex_b1.hex_74.Thm_N4Code_count_involution_map


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (h07 : Columns07 C) (i : ℕ) :
    count (swapRows02Code C) i = count C (swapVal02 i) := by
  exact count_involution_map C (swapRows02Code C) swapVal02
    (colVal_swapRows02Code C h07) swapVal02_idem i
end N4Code
