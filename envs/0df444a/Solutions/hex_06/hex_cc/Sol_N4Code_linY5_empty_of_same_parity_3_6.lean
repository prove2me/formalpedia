-- Prove2me | solution 1 for N4Code.linY5_empty_of_same_parity_3_6
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:39:48.619823+00:00
-- url     : https://prove2.me/submissions/36eed7d8-37ba-42ac-971b-6871ff2603b1

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_22.hex_90.Thm_N4Code_linY5_implies_not_same_parity_3_6

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 : ℕ} (h : Even n3 ↔ Even n6)
    (y : Word (n3 + n5 + n6)) (t : Fin (n3 + n5 + n6))
    (hcol : linearCode n3 n5 n6 t = col3) :
    ¬ linY5 (linearCode n3 n5 n6) t y := by
  intro hy
  exact (linY5_implies_not_same_parity_3_6 y t hcol hy) h
end N4Code
