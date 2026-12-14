-- Prove2me | solution 1 for sudoku16_xor_weight55_paired_panel_cases
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T22:37:39.137967+00:00
-- url     : https://prove2.me/submissions/74796d11-1963-4f09-82b5-272c3ca63ec5
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_82.hex_4e.Def_sudoku16_xor_weight55_input_recipe
import Definitions.hex_b3.hex_f1.Def_sudoku16_xor_weight55_initial_clause_table
import Definitions.hex_5b.hex_c0.Def_sudoku16_xor_weight55_paired_panel_patterns
import Theorems.hex_ef.hex_4b.Thm_sudoku16_xor_weight55_panel13_excludes_1c82
import Theorems.hex_f4.hex_19.Thm_sudoku16_xor_weight55_paired_panel_cases_without_1c82
theorem solution : ∀ u ∈ Weight55Panels.patterns, ∀ v ∈ Weight55Panels.patterns, ∀ a : Nat → Bool, Weight55Panels.Matches a 7 u → Weight55Panels.Matches a 13 v → ¬ (∀ j < 16854, FastRUP.Sat a (Xor55Public.inputDb j)) := by
  intro u hu v hv a mu mv
  by_cases h : v = 0x1c82
  · subst v
    exact sudoku16_xor_weight55_panel13_excludes_1c82 a mv
  · exact sudoku16_xor_weight55_paired_panel_cases_without_1c82 u hu v (List.mem_filter.mpr ⟨hv,by simpa using h⟩) a mu mv
