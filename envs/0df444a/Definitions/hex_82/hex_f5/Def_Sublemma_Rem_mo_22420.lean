-- Prove2me | Definitions.hex_82.hex_f5.Def_Sublemma_Rem_mo_22420
-- name    : Sublemma_Rem_mo_22420
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:23:54.311017+00:00
-- url     : https://prove2.me/theorems/82f534ee-b977-57c6-a8f0-7b4d8b4f470a
-- title:
--   Helpers for mo:22420
-- statement:
--   Lean definitions for Catalan Hankel determinants as determinants of the matrices `H_n^{(p)}(0, 0)`.
--
--   Source: https://mathoverflow.net/questions/22420
-- source:
--   https://mathoverflow.net/questions/22420

import Mathlib

set_option autoImplicit false

namespace Problem

/-- The sequence `(1, 0, 1, 0, 2, 0, 5, 0, 14, 0, ...)`: Catalan numbers at even indices, zero at odd. -/
def a (m : ℕ) : ℤ := if m % 2 = 0 then (catalan (m / 2) : ℤ) else 0

/-- `H_n^{(0)}(k, c)`: entry `1` if `i + j = k + 2l` (`l ≥ 0`) and `|j - i| ≤ k`, else `0`. -/
def base (n k : ℕ) : Matrix (Fin n) (Fin n) ℤ := fun i j =>
  if k ≤ (i : ℕ) + j ∧ ((i : ℕ) + j - k) % 2 = 0 ∧ (i : ℤ) - j ≤ k ∧ (j : ℤ) - i ≤ k then 1 else 0

/-- `H_n^{(p)}(k, c)`, by the recursion on `p` from the question. -/
def H (n : ℕ) (c : ℤ) (p : ℕ) : ℕ → Matrix (Fin n) (Fin n) ℤ :=
  Nat.rec (fun k => base n k)
    (fun _ ih k => Nat.casesOn k (c • ih 0 + ih 1) (fun k' => ih k' + c • ih (k' + 1) + ih (k' + 2)))
    p

end Problem


