-- Prove2me | solution 1 for sudoku16_xor_all_71_normalized_84_clue_cases_hold
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T12:39:31.002154+00:00
-- url     : https://prove2.me/submissions/46e483d5-752c-4384-8a1e-8c645c3c851f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_5c.hex_c5.Thm_sudoku16_xor_84_normalized_weight_63_is_excluded
import Theorems.hex_1b.hex_50.Thm_sudoku16_xor_84_remaining_70_normalized_cases_after_the_fifteen_panel_family
import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case
theorem joinAcceptedFifteen (finished : sudoku16_xor_84_normalized_case 59) (remaining : ∀ i : Fin 71, i≠59 → sudoku16_xor_84_normalized_case i) : ∀ i : Fin 71, sudoku16_xor_84_normalized_case i := by
  intro i
  by_cases same : i=59
  · subst i; exact finished
  · exact remaining i same
theorem solution : ∀ i : Fin 71, sudoku16_xor_84_normalized_case i := joinAcceptedFifteen sudoku16_xor_84_normalized_weight_63_is_excluded sudoku16_xor_84_remaining_70_normalized_cases_after_the_fifteen_panel_family
