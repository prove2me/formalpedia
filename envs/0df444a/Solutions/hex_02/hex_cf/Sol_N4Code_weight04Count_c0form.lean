-- Prove2me | solution 1 for N4Code.weight04Count_c0form
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:58:00.467445+00:00
-- url     : https://prove2.me/submissions/8071c5ee-9fc7-4804-95d4-e90fa42b35a7

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Theorems.hex_14.hex_ae.Thm_N4Code_C0form_types
import Theorems.hex_8c.hex_25.Thm_N4Code_colOfNat_colVal
import Theorems.hex_f0.hex_5d.Thm_N4Code_colVal_eq_zero_iff_col0
import Theorems.hex_8c.hex_dd.Thm_N4Code_count_eq_card


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (h : C0form C) :
    weight04Count C = count C 0 := by
  unfold weight04Count
  rw [count_eq_card]
  congr 1
  ext t
  constructor
  · intro hw
    have hw' := (Finset.mem_filter.mp hw).2
    rcases C0form_types C h t with h0 | h5 | h6
    · exact Finset.mem_filter.mpr ⟨by simp, h0⟩
    · exfalso
      have hc5 : C t = colOfNat 5 := by rw [← colOfNat_colVal (C t), h5]
      have hw5 : colWeight (C t) = 2 := by rw [hc5]; decide
      rcases hw' with h0' | h4' <;> omega
    · exfalso
      have hc6 : C t = colOfNat 6 := by rw [← colOfNat_colVal (C t), h6]
      have hw6 : colWeight (C t) = 2 := by rw [hc6]; decide
      rcases hw' with h0' | h4' <;> omega
  · intro hv
    have hv' := (Finset.mem_filter.mp hv).2
    have hc : C t = col0 := (colVal_eq_zero_iff_col0 (C t)).mp hv'
    exact Finset.mem_filter.mpr ⟨by simp, by rw [hc]; decide⟩
end N4Code
