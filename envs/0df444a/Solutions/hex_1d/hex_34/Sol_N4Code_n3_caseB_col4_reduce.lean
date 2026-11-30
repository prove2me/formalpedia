-- Prove2me | solution 1 for N4Code.n3_caseB_col4_reduce
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:09:51.062575+00:00
-- url     : https://prove2.me/submissions/29a92d62-a99d-479a-8805-505f4db45ff1

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
import Theorems.hex_88.hex_a8.Thm_N4Code_n3_caseB_types_346
import Theorems.hex_8c.hex_25.Thm_N4Code_colOfNat_colVal
import Theorems.hex_d2.hex_0b.Thm_N4Code_count_pos_of_colVal
import Theorems.hex_7a.hex_34.Thm_N4Code_exists_col_of_colVal
import Theorems.hex_83.hex_a6.Thm_N4Code_rowPermutedCode_equiv


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution (C : Code 3)
    (hcols : ∀ t : Fin 3, 1 ≤ colVal (C t) ∧ colVal (C t) ≤ 7)
    (h4 : 0 < count C 4) (h1 : count C 1 = 0) (h2 : count C 2 = 0) (h7 : count C 7 = 0) :
    ∃ Ct : Code 3, Equivalent C Ct ∧ 0 < count Ct 1 ∧
      (∀ t : Fin 3, colVal (Ct t) = 1 ∨ colVal (Ct t) = 3 ∨ colVal (Ct t) = 5 ∨ colVal (Ct t) = 6) := by
  let Ct : Code 3 := rowPermutedCode rho13 C
  refine ⟨Ct, rowPermutedCode_equiv rho13 C, ?_, ?_⟩
  · have h4pos : 1 ≤ count C 4 := by omega
    rcases exists_col_of_colVal C 4 h4pos with ⟨t, ht⟩
    have hc : C t = colOfNat 4 := by rw [← colOfNat_colVal (C t), ht]
    have hct : Ct t = col1 := by
      change rowPermute rho13 (C t) = col1
      rw [hc]
      decide
    exact count_pos_of_colVal Ct t (by rw [hct]; decide)
  · intro t
    rcases n3_caseB_types_346 C hcols h1 h2 h7 t with hv3 | hv4 | hv5 | hv6
    · have hc : C t = colOfNat 3 := by rw [← colOfNat_colVal (C t), hv3]
      change colVal (rowPermute rho13 (C t)) = 1 ∨ colVal (rowPermute rho13 (C t)) = 3 ∨
        colVal (rowPermute rho13 (C t)) = 5 ∨ colVal (rowPermute rho13 (C t)) = 6
      rw [hc]
      decide
    · have hc : C t = colOfNat 4 := by rw [← colOfNat_colVal (C t), hv4]
      change colVal (rowPermute rho13 (C t)) = 1 ∨ colVal (rowPermute rho13 (C t)) = 3 ∨
        colVal (rowPermute rho13 (C t)) = 5 ∨ colVal (rowPermute rho13 (C t)) = 6
      rw [hc]
      decide
    · have hc : C t = colOfNat 5 := by rw [← colOfNat_colVal (C t), hv5]
      change colVal (rowPermute rho13 (C t)) = 1 ∨ colVal (rowPermute rho13 (C t)) = 3 ∨
        colVal (rowPermute rho13 (C t)) = 5 ∨ colVal (rowPermute rho13 (C t)) = 6
      rw [hc]
      decide
    · have hc : C t = colOfNat 6 := by rw [← colOfNat_colVal (C t), hv6]
      change colVal (rowPermute rho13 (C t)) = 1 ∨ colVal (rowPermute rho13 (C t)) = 3 ∨
        colVal (rowPermute rho13 (C t)) = 5 ∨ colVal (rowPermute rho13 (C t)) = 6
      rw [hc]
      decide
end N4Code
