-- Prove2me | solution 1 for N4Code.n3_classify_class2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:12:07.307661+00:00
-- url     : https://prove2.me/submissions/42e28a60-e195-4c18-aced-99b5bbef95a6

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
import Theorems.hex_a6.hex_a4.Thm_N4Code_n3_classify_class1
import Theorems.hex_b6.hex_75.Thm_N4Code_class2_to_class1
import Theorems.hex_4d.hex_2b.Thm_N4Code_universalStrictBetter_of_eq_left


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution (C : Code 3) (h : ClassII C) : StrictBetter3 C := by
  rcases class2_to_class1 C h with ⟨C', hclass1, heq, hcnt⟩
  rcases n3_classify_class1 C' hclass1 with ⟨D, hD⟩
  exact ⟨D, universalStrictBetter_of_eq_left hD heq⟩
end N4Code
