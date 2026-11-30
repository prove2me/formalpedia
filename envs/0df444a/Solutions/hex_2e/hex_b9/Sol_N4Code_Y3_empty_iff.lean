-- Prove2me | solution 1 for N4Code.Y3_empty_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:28:38.962681+00:00
-- url     : https://prove2.me/submissions/17aee8dc-4a08-4b79-a4f0-60947c45bfc0

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_5f.hex_8e.Thm_N4Code_Y3_empty_of_w03_w13_odd
import Theorems.hex_9a.hex_38.Thm_N4Code_Y3_empty_of_cond2
import Theorems.hex_d9.hex_ac.Thm_N4Code_Y3_empty_of_cond3
import Theorems.hex_51.hex_11.Thm_N4Code_Y3_empty_iff_cond2
import Theorems.hex_2d.hex_93.Thm_N4Code_Y3_empty_iff_cond3

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (hcol : C t = col1)
    (heven : Even (hammingDist (row2 C) (row3 C))) (h07 : Columns07 C) :
    (∀ y : Word n, ¬ Y3 C t y) ↔
      (Odd (hammingDist (row0 C) (row2 C)) ∧
        Odd (hammingDist (row1 C) (row2 C))) ∨
      (count C 1 = 1 ∧ count C 2 = 0 ∧ count C 4 = 0 ∧ count C 5 = 0 ∧
          count C 7 = 0 ∧ Odd (count C 3) ∧ Odd (count C 6)) ∨
      (count C 1 = 1 ∧ count C 2 = 0 ∧ count C 4 = 0 ∧ count C 6 = 0 ∧
          count C 7 = 0 ∧ Odd (count C 3) ∧ Odd (count C 5)) := by
  constructor
  · intro h
    by_cases hAe : Even (hammingDist (row0 C) (row2 C))
    · right
      left
      exact (Y3_empty_iff_cond2 C t hcol h07 hAe heven).1 h
    · have hAo : Odd (hammingDist (row0 C) (row2 C)) := Nat.not_even_iff_odd.mp hAe
      by_cases hBe : Even (hammingDist (row1 C) (row2 C))
      · right
        right
        exact (Y3_empty_iff_cond3 C t hcol h07 hAo hBe heven).1 h
      · left
        exact ⟨hAo, Nat.not_even_iff_odd.mp hBe⟩
  · intro h
    rcases h with hi | hii | hiii
    · rcases hi with ⟨hw0, hw1⟩
      exact Y3_empty_of_w03_w13_odd C t hcol hw0 hw1
    · rcases hii with ⟨h1, h2, h4, h5, h7, h3o, h6o⟩
      exact Y3_empty_of_cond2 C t hcol h07 h1 h2 h4 h5 h7 h3o h6o
    · rcases hiii with ⟨h1, h2, h4, h6, h7, h3o, h5o⟩
      exact Y3_empty_of_cond3 C t hcol h07 h1 h2 h4 h6 h7 h3o h5o
end N4Code
