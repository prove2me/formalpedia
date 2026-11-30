-- Prove2me | solution 1 for N4Code.n3_caseC_no7_reduce
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:11:22.627996+00:00
-- url     : https://prove2.me/submissions/80519548-b971-48a3-b6a5-f249f22b2c8e

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
import Theorems.hex_8c.hex_25.Thm_N4Code_colOfNat_colVal
import Theorems.hex_d2.hex_0b.Thm_N4Code_count_pos_of_colVal
import Theorems.hex_38.hex_f7.Thm_N4Code_equivalent_trans
import Theorems.hex_7a.hex_34.Thm_N4Code_exists_col_of_colVal
import Theorems.hex_1d.hex_2c.Thm_N4Code_flip236_equiv
import Theorems.hex_83.hex_a6.Thm_N4Code_rowPermutedCode_equiv


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution (C : Code 3)
    (hcols : ∀ t : Fin 3, 1 ≤ colVal (C t) ∧ colVal (C t) ≤ 7)
    (h7z : count C 7 = 0)
    (h1 : 0 < count C 1) (h2 : 0 < count C 2) :
    ∃ Ct : Code 3, Equivalent C Ct ∧ 0 < count Ct 1 ∧ 0 < count Ct 7 ∧
      (∀ t : Fin 3, 1 ≤ colVal (Ct t) ∧ colVal (Ct t) ≤ 7) := by
  let Ct : Code 3 := rowPermutedCode rho02 (flip236 C)
  have hEq : Equivalent C Ct :=
    equivalent_trans (flip236_equiv C) (rowPermutedCode_equiv rho02 (flip236 C))
  refine ⟨Ct, hEq, ?_, ?_⟩
  · have h1pos : 1 ≤ count C 1 := by omega
    rcases exists_col_of_colVal C 1 h1pos with ⟨t, ht⟩
    have hc : C t = colOfNat 1 := by rw [← colOfNat_colVal (C t), ht]
    have hct : Ct t = col1 := by
      change rowPermute rho02 (if colVal (C t) = 2 ∨ colVal (C t) = 3 ∨ colVal (C t) = 6 then flipCol (C t) else C t) = col1
      rw [hc]
      decide
    exact count_pos_of_colVal Ct t (by rw [hct]; decide)
  · constructor
    · have h2pos : 1 ≤ count C 2 := by omega
      rcases exists_col_of_colVal C 2 h2pos with ⟨t, ht⟩
      have hc : C t = colOfNat 2 := by rw [← colOfNat_colVal (C t), ht]
      have hct : Ct t = col7 := by
        change rowPermute rho02 (if colVal (C t) = 2 ∨ colVal (C t) = 3 ∨ colVal (C t) = 6 then flipCol (C t) else C t) = col7
        rw [hc]
        decide
      exact count_pos_of_colVal Ct t (by rw [hct]; decide)
    · intro t
      rcases hcols t with ⟨hge, hle⟩
      change 1 ≤ colVal (rowPermute rho02
          (if colVal (C t) = 2 ∨ colVal (C t) = 3 ∨ colVal (C t) = 6 then flipCol (C t) else C t)) ∧
        colVal (rowPermute rho02
          (if colVal (C t) = 2 ∨ colVal (C t) = 3 ∨ colVal (C t) = 6 then flipCol (C t) else C t)) ≤ 7
      have hc : C t = colOfNat (colVal (C t)) := (colOfNat_colVal (C t)).symm
      have hcases : colVal (C t) = 1 ∨ colVal (C t) = 2 ∨ colVal (C t) = 3 ∨ colVal (C t) = 4 ∨
          colVal (C t) = 5 ∨ colVal (C t) = 6 ∨ colVal (C t) = 7 := by omega
      rcases hcases with hv1 | hv2 | hv3 | hv4 | hv5 | hv6 | hv7
      · have hct : C t = colOfNat 1 := by rw [← colOfNat_colVal (C t), hv1]
        rw [hct]
        decide
      · have hct : C t = colOfNat 2 := by rw [← colOfNat_colVal (C t), hv2]
        rw [hct]
        decide
      · have hct : C t = colOfNat 3 := by rw [← colOfNat_colVal (C t), hv3]
        rw [hct]
        decide
      · have hct : C t = colOfNat 4 := by rw [← colOfNat_colVal (C t), hv4]
        rw [hct]
        decide
      · have hct : C t = colOfNat 5 := by rw [← colOfNat_colVal (C t), hv5]
        rw [hct]
        decide
      · have hct : C t = colOfNat 6 := by rw [← colOfNat_colVal (C t), hv6]
        rw [hct]
        decide
      · have h7pos : 1 ≤ count C 7 := count_pos_of_colVal C t hv7
        omega
end N4Code
