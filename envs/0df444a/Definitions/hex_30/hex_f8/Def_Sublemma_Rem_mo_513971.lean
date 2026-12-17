-- Prove2me | Definitions.hex_30.hex_f8.Def_Sublemma_Rem_mo_513971
-- name    : Sublemma_Rem_mo_513971
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:55:21.558957+00:00
-- url     : https://prove2.me/theorems/30f80c45-89ed-5622-875b-797e380effe3
-- title:
--   Helpers for mo:513971
-- statement:
--   Lean definitions for Mean convergence time of alternating lexicographic row and column sorting.
--
--   Source: https://mathoverflow.net/questions/513971
-- source:
--   https://mathoverflow.net/questions/513971

import Mathlib

set_option autoImplicit false

namespace Problem

/-- Lexicographic comparison of 0/1 words of equal length, with `false < true`. -/
def lexLe : List Bool → List Bool → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a = b then lexLe as bs else (!a && b)

/-- Sort the rows into increasing lexicographic order. -/
def rowSort (M : List (List Bool)) : List (List Bool) :=
  M.insertionSort (fun r s => lexLe r s = true)

/-- Sort the columns into increasing lexicographic order (each column read top to bottom). -/
def colSort (M : List (List Bool)) : List (List Bool) :=
  (rowSort M.transpose).transpose

/-- `iter t M` is `A^(t)`: step 1 sorts rows, step 2 sorts columns, and so on. -/
def iter : ℕ → List (List Bool) → List (List Bool)
  | 0, M => M
  | t + 1, M => if t % 2 = 0 then rowSort (iter t M) else colSort (iter t M)

/-- Fixed by both the row sort and the column sort. -/
def Stable (M : List (List Bool)) : Prop :=
  rowSort M = M ∧ colSort M = M

instance (M : List (List Bool)) : Decidable (Stable M) := by
  unfold Stable; exact inferInstance

/-- The list of rows of a matrix. -/
def toRows {n : ℕ} (A : Fin n → Fin n → Bool) : List (List Bool) :=
  List.ofFn (fun i => List.ofFn (A i))

end Problem


