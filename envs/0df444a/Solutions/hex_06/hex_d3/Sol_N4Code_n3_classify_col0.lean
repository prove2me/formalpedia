-- Prove2me | solution 1 for N4Code.n3_classify_col0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:09:07.643859+00:00
-- url     : https://prove2.me/submissions/bc7104ab-d232-4575-b99b-febdbab7c7f8

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
import Theorems.hex_29.hex_c1.Thm_N4Code_n3_c0form_equiv_CA
import Theorems.hex_d2.hex_0b.Thm_N4Code_count_pos_of_colVal
import Theorems.hex_38.hex_f7.Thm_N4Code_equivalent_trans
import Theorems.hex_77.hex_8d.Thm_N4Code_zero_column_strict


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution (C : Code 3) (t : Fin 3) (ht0 : C t = col0) :
    InSet3 C ∨ StrictBetter3 C := by
  by_cases hc0 : ∃ C0 : Code 3, Equivalent C C0 ∧
      count C0 0 + count C0 5 + count C0 6 = 3 ∧ Odd (count C0 5) ∧ Odd (count C0 6)
  · rcases hc0 with ⟨C0, hEq, hcnt, h5o, h6o⟩
    have hc0f : C0form C0 := ⟨hcnt, h5o, h6o⟩
    have hCA : Equivalent C0 CA := n3_c0form_equiv_CA C0 hc0f
    exact Or.inl ⟨CA, equivalent_trans hEq hCA, by simp [InOptimal3]⟩
  · have h0pos : 1 ≤ count C 0 := by
      have hcv : colVal (C t) = 0 := by rw [ht0]; decide
      exact count_pos_of_colVal C t hcv
    rcases zero_column_strict C h0pos hc0 with ⟨t', ht'0, s', hs', hstrict⟩
    exact Or.inr ⟨replaceColumn C t' s', hstrict⟩
end N4Code
