-- Prove2me | solution 1 for N4Code.hammingDist_row2_row3_of_types1356
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:01:04.983805+00:00
-- url     : https://prove2.me/submissions/29b0f5bd-ae29-472c-8357-6201e5d9ce7c

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_5d.hex_38.Thm_N4Code_hammingDist_rows_of_types


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n)
    (h : ∀ t : Fin n, colVal (C t) = 1 ∨ colVal (C t) = 3 ∨ colVal (C t) = 5 ∨ colVal (C t) = 6) :
    hammingDist (row2 C) (row3 C) = count C 1 + count C 5 + count C 6 := by
  have hS : ∀ t : Fin n, colVal (C t) ∈ ({1, 3, 5, 6} : Finset ℕ) := by
    intro t
    rcases h t with h1 | h3 | h5 | h6
    · simp [h1]
    · simp [h3]
    · simp [h5]
    · simp [h6]
  unfold row2 row3
  rw [hammingDist_rows_of_types C ⟨2, by decide⟩ ⟨3, by decide⟩ ({1, 3, 5, 6} : Finset ℕ) hS]
  have h1a : (1 : ℕ).testBit 1 = false := by decide
  have h3a : (3 : ℕ).testBit 1 = true := by decide
  have h5a : (5 : ℕ).testBit 1 = false := by decide
  have h6a : (6 : ℕ).testBit 1 = true := by decide
  simp [Finset.sum_insert, h1a, h3a, h5a, h6a]
  omega
end N4Code
