-- Prove2me | solution 1 for N4Code.n3_classify_columns_114
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T07:21:31.370856+00:00
-- url     : https://prove2.me/submissions/4c435750-0dae-4946-a864-32ed58919cf0

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
import Theorems.hex_b9.hex_2c.Thm_N4Code_classify3_of_equiv
import Theorems.hex_b0.hex_4e.Thm_N4Code_n3_classify_has_0_or_15
import Theorems.hex_a4.hex_27.Thm_N4Code_colVal_1_to_14_of_ne_0_15
import Theorems.hex_a0.hex_02.Thm_N4Code_n3_classify_columns17
import Theorems.hex_21.hex_b4.Thm_N4Code_flipHighColumns_equiv
import Theorems.hex_29.hex_69.Thm_N4Code_flipHighColumns_mem17


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution (C : Code 3) : InSet3 C ∨ StrictBetter3 C := by
  by_cases h015 : ∃ t : Fin 3, C t = col0 ∨ C t = col15
  · exact n3_classify_has_0_or_15 C h015
  · let C1 : Code 3 := flipHighColumns C
    have hEq1 : Equivalent C C1 := flipHighColumns_equiv C
    have hcolsC : ∀ t : Fin 3, 1 ≤ colVal (C t) ∧ colVal (C t) ≤ 14 := by
      intro t
      exact colVal_1_to_14_of_ne_0_15
        (fun heq => h015 ⟨t, Or.inl heq⟩)
        (fun heq => h015 ⟨t, Or.inr heq⟩)
    have hcols1 : ∀ t : Fin 3, 1 ≤ colVal (C1 t) ∧ colVal (C1 t) ≤ 7 := by
      intro t
      have hm := flipHighColumns_mem17 C hcolsC t
      have hm' : colVal (C1 t) = 1 ∨ colVal (C1 t) = 2 ∨ colVal (C1 t) = 3 ∨ colVal (C1 t) = 4 ∨
          colVal (C1 t) = 5 ∨ colVal (C1 t) = 6 ∨ colVal (C1 t) = 7 := by
        simpa [Finset.mem_insert, Finset.mem_singleton] using hm
      rcases hm' with hv1 | hv2 | hv3 | hv4 | hv5 | hv6 | hv7 <;> constructor <;> omega
    exact classify3_of_equiv hEq1 (n3_classify_columns17 C1 hcols1)
end N4Code
