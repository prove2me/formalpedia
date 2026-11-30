-- Prove2me | solution 1 for N4Code.one_bit_flip
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:29:15.926643+00:00
-- url     : https://prove2.me/submissions/f8674d70-b10f-44b1-a565-fd5c6106dfae

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_ff.hex_cc.Thm_N4Code_Y5_empty_of_even_w23
import Theorems.hex_81.hex_56.Thm_N4Code_one_bit_flip_better
import Theorems.hex_2e.hex_b9.Thm_N4Code_Y3_empty_iff
import Theorems.hex_13.hex_c5.Thm_N4Code_cumulative_no_y5


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C C' : Code n) (t : Fin n)
    (hcol : C t = col1) (hcol' : C' t = col3)
    (hsame : ∀ u : Fin n, u ≠ t → C' u = C u)
    (heven : Even (hammingDist (row2 C) (row3 C)))
    (h07 : Columns07 C) :
    UniversalBetter C' C ∧
      (UniversalEqual C' C ↔
        (Odd (hammingDist (row0 C) (row2 C)) ∧
          Odd (hammingDist (row1 C) (row2 C))) ∨
        (count C 1 = 1 ∧ count C 2 = 0 ∧ count C 4 = 0 ∧ count C 5 = 0 ∧
            count C 7 = 0 ∧ Odd (count C 3) ∧ Odd (count C 6)) ∨
        (count C 1 = 1 ∧ count C 2 = 0 ∧ count C 4 = 0 ∧ count C 6 = 0 ∧
            count C 7 = 0 ∧ Odd (count C 3) ∧ Odd (count C 5))) := by
  constructor
  · exact one_bit_flip_better C C' t hcol hcol' hsame heven
  · have h := (cumulative_no_y5 C C' t hcol hcol' hsame
      (Y5_empty_of_even_w23 C t hcol heven)).2
    rw [h]
    exact Y3_empty_iff C t hcol heven h07
end N4Code
