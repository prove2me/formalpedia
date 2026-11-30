-- Prove2me | solution 1 for N4Code.n3_class1_equiv_166
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:09:44.544345+00:00
-- url     : https://prove2.me/submissions/0acc1bff-ffaf-441b-94ff-41f5255a2e0e

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
import Theorems.hex_eb.hex_12.Thm_N4Code_equiv_1xx_of_counts
import Theorems.hex_fc.hex_fa.Thm_N4Code_n3_class1_types_166
import Theorems.hex_5c.hex_6e.Thm_N4Code_colVal_eq_six_iff_col6


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution (C : Code 3) (h : ClassI C) (h1 : count C 1 = 1) (h6 : count C 6 = 2) :
    Equivalent C code166 :=
  equiv_1xx_of_counts C col6 6 (fun c hc => (colVal_eq_six_iff_col6 c).mp hc) (by decide) (by norm_num) h1 h6 (n3_class1_types_166 C h h1 h6)
end N4Code
