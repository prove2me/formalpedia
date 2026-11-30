-- Prove2me | solution 1 for N4Code.F2_rows_all
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:08:11.598062+00:00
-- url     : https://prove2.me/submissions/1695fe59-bbdb-4334-a9fa-2fa952d4fa6f

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
import Theorems.hex_5d.hex_6a.Thm_N4Code_word2_cases
import Theorems.hex_47.hex_5c.Thm_N4Code_F2_row0
import Theorems.hex_f9.hex_ac.Thm_N4Code_F2_row1
import Theorems.hex_82.hex_4f.Thm_N4Code_F2_row2
import Theorems.hex_17.hex_39.Thm_N4Code_F2_row3

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution (y : Word 2) : ∃ j : Fin 4, row F2 j = y := by
  rcases word2_cases y with hy | hy | hy | hy
  · exact ⟨0, by simpa [F2_row0] using hy.symm⟩
  · exact ⟨1, by simpa [F2_row1] using hy.symm⟩
  · exact ⟨2, by simpa [F2_row2] using hy.symm⟩
  · exact ⟨3, by simpa [F2_row3] using hy.symm⟩
end N4Code
