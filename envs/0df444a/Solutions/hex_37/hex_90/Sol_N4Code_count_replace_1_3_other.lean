-- Prove2me | solution 1 for N4Code.count_replace_1_3_other
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:09:19.430399+00:00
-- url     : https://prove2.me/submissions/44c3768f-26ff-4291-92f2-410d4f35c8c1

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_65.hex_17.Thm_N4Code_count_replace_eq


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (ht : C t = col1)
    (i : ℕ) (h1 : i ≠ 1) (h3 : i ≠ 3) :
    count (replaceColumn C t col3) i = count C i := by
  exact count_replace_eq C t col3 i
    (by rw [ht]; intro h; exact h1 (h.symm.trans (by decide : colVal col1 = 1)))
    (by intro h; exact h3 (h.symm.trans (by decide : colVal col3 = 3)))
end N4Code
