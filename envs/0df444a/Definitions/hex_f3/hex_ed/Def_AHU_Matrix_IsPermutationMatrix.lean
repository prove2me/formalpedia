-- Prove2me | Definitions.hex_f3.hex_ed.Def_AHU_Matrix_IsPermutationMatrix
-- name    : AHU_Matrix_IsPermutationMatrix
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:51:29.297109+00:00
-- url     : https://prove2.me/theorems/f3edb84f-3da7-537e-bd3e-72a94bcf0497
-- title:
--   Permutation matrices (§6.1, p. 229)
-- statement:
--   A **permutation matrix** is a matrix of $0$'s and $1$'s such that each row and each column has exactly one $1$.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), §6.1 (definition of permutation matrix), p. 229

import Mathlib

/-!
Permutation matrices — Aho, Hopcroft & Ullman, *The Design and Analysis of Computer Algorithms*
(1974), §6.1, p. 229.
-/

namespace AHU.Matrix

variable {α : Type*}

/-- A *permutation matrix* is a matrix of `0`'s and `1`'s such that each row and each column has
exactly one `1` (p. 229). -/
def IsPermutationMatrix [Zero α] [One α] {n : ℕ} (P : _root_.Matrix (Fin n) (Fin n) α) : Prop :=
  (∀ i j : Fin n, P i j = 0 ∨ P i j = 1) ∧
  (∀ i : Fin n, ∃! j : Fin n, P i j = 1) ∧
  (∀ j : Fin n, ∃! i : Fin n, P i j = 1)

end AHU.Matrix


