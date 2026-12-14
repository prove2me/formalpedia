-- Prove2me | solution 1 for sudoku16_xor_weight55_initial_clauses_follow_from_trace_formula
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T22:02:41.876302+00:00
-- url     : https://prove2.me/submissions/a6260b64-1ba4-4928-b392-79fd4307750e

import Definitions.hex_82.hex_4e.Def_sudoku16_xor_weight55_input_recipe
import Definitions.hex_b3.hex_f1.Def_sudoku16_xor_weight55_initial_clause_table
import Theorems.hex_e3.hex_d7.Thm_sudoku16_xor_weight55_initial_clauses_follow_from_trace_formula_0_4096
import Theorems.hex_09.hex_2f.Thm_sudoku16_xor_weight55_initial_clauses_follow_from_trace_formula_4096_8192
import Theorems.hex_53.hex_92.Thm_sudoku16_xor_weight55_initial_clauses_follow_from_trace_formula_8192_12288
import Theorems.hex_69.hex_72.Thm_sudoku16_xor_weight55_initial_clauses_follow_from_trace_formula_12288_16384
import Theorems.hex_4c.hex_f5.Thm_sudoku16_xor_weight55_initial_clauses_follow_from_trace_formula_16384_16854
theorem solution : ∀ a, Weight55CNF.formula.Sat a → ∀ j, 0 ≤ j → j < 16854 → FastRUP.Sat a (Xor55Public.inputDb j) := by
  intro a model j lo hi
  by_cases h4096 : j < 4096
  · exact sudoku16_xor_weight55_initial_clauses_follow_from_trace_formula_0_4096 a model j (by omega) h4096
  by_cases h8192 : j < 8192
  · exact sudoku16_xor_weight55_initial_clauses_follow_from_trace_formula_4096_8192 a model j (by omega) h8192
  by_cases h12288 : j < 12288
  · exact sudoku16_xor_weight55_initial_clauses_follow_from_trace_formula_8192_12288 a model j (by omega) h12288
  by_cases h16384 : j < 16384
  · exact sudoku16_xor_weight55_initial_clauses_follow_from_trace_formula_12288_16384 a model j (by omega) h16384
  exact sudoku16_xor_weight55_initial_clauses_follow_from_trace_formula_16384_16854 a model j (by omega) hi
