-- Prove2me | solution 1 for N4Code.linY5_implies_not_same_parity_3_6
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:39:12.655266+00:00
-- url     : https://prove2.me/submissions/0a3bf87f-d97b-4563-ac46-950c577466ed

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_d9.hex_f7.Thm_N4Code_linY5_true_implies
import Theorems.hex_a9.hex_ee.Thm_N4Code_linY5_false_implies
import Theorems.hex_21.hex_ce.Thm_N4Code_linear_e1e3_implies_not_same_parity_3_6
import Theorems.hex_34.hex_dc.Thm_N4Code_linear_e2e0_implies_not_same_parity_3_6

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6))
    (t : Fin (n3 + n5 + n6)) (hcol : linearCode n3 n5 n6 t = col3)
    (hy : linY5 (linearCode n3 n5 n6) t y) :
    ¬ (Even n3 ↔ Even n6) := by
  by_cases ht : y t = true
  · exact linear_e1e3_implies_not_same_parity_3_6 y (linY5_true_implies y t hcol ht hy)
  · have ht' : y t = false := by simp [ht]
    exact linear_e2e0_implies_not_same_parity_3_6 y (linY5_false_implies y t hcol ht' hy)
end N4Code
