-- Prove2me | solution 1 for N4Code.n3_types_116
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:10:51.602163+00:00
-- url     : https://prove2.me/submissions/3e0b1e9e-c3d4-49ad-bb4b-c7d982f4a6b7

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
import Theorems.hex_d2.hex_0b.Thm_N4Code_count_pos_of_colVal


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution (C : Code 3) (hcols : ∀ t : Fin 3, colVal (C t) = 1 ∨ colVal (C t) = 3 ∨ colVal (C t) = 5 ∨ colVal (C t) = 6)
    (h3 : count C 3 = 0) (h5 : count C 5 = 0) :
    ∀ t : Fin 3, colVal (C t) = 1 ∨ colVal (C t) = 6 := by
  intro t
  rcases hcols t with hv1 | hv3 | hv5 | hv6
  · left; exact hv1
  · exfalso; have hp : 1 ≤ count C 3 := count_pos_of_colVal C t hv3; omega
  · exfalso; have hp : 1 ≤ count C 5 := count_pos_of_colVal C t hv5; omega
  · right; exact hv6
end N4Code
