-- Prove2me | solution 1 for N4Code.rows_subset_replace_col6_col3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:14:23.996042+00:00
-- url     : https://prove2.me/submissions/32487d4b-0e19-4822-be0b-834c5fac10a9

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (hall : ∀ u, C u = col6) :
    ∀ j : Fin 4, ∃ j' : Fin 4, row C j = row (replaceColumn C t col3) j' := by
  intro j
  fin_cases j
  · refine ⟨0, ?_⟩; funext u; by_cases hu : u = t <;> simp [row, replaceColumn, hu, hall]; decide
  · refine ⟨2, ?_⟩; funext u; by_cases hu : u = t <;> simp [row, replaceColumn, hu, hall] <;> decide
  · refine ⟨2, ?_⟩; funext u; by_cases hu : u = t <;> simp [row, replaceColumn, hu, hall]; decide
  · refine ⟨0, ?_⟩; funext u; by_cases hu : u = t <;> simp [row, replaceColumn, hu, hall] <;> decide
end N4Code
