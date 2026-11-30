-- Prove2me | solution 1 for N4Code.inSet3_of_equiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:59:42.905285+00:00
-- url     : https://prove2.me/submissions/8f9d9525-9100-490f-94d3-e1d4d13d6d36

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
import Theorems.hex_38.hex_f7.Thm_N4Code_equivalent_trans


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {C Ct : Code 3} (hEq : Equivalent C Ct) (hIn : InSet3 Ct) :
    InSet3 C := by
  rcases hIn with ⟨C', hEq', hIn'⟩
  exact ⟨C', equivalent_trans hEq hEq', hIn'⟩
end N4Code
