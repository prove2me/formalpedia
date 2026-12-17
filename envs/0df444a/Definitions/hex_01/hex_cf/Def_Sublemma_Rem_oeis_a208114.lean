-- Prove2me | Definitions.hex_01.hex_cf.Def_Sublemma_Rem_oeis_a208114
-- name    : Sublemma_Rem_oeis_a208114
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:57.56942+00:00
-- url     : https://prove2.me/theorems/01cf846d-213e-58ae-8c76-66d2e21918b0
-- title:
--   Helpers for oeis:a208114
-- statement:
--   Lean definitions for A208114: Number of n X 4 0..1 arrays avoiding 0 0 0 and 0 1 0 horizontally and 0 0 1 and 0 1 1 vertically..
--
--   Source: https://oeis.org/A208114
-- source:
--   https://oeis.org/A208114

import Mathlib

set_option autoImplicit false

namespace Problem

/-- The entry of `x` in row `i`, column `j` (`0` outside the array). -/
def get {r c : ℕ} (x : Fin r → Fin c → Fin 2) (i j : ℕ) : ℕ :=
  if h : i < r ∧ j < c then (x ⟨i, h.1⟩ ⟨j, h.2⟩ : ℕ) else 0

/-- `x` avoids the two patterns horizontally (three consecutive entries of a row, read left to
right) and the two patterns vertically (three consecutive entries of a column, read top to
bottom). -/
def avoids {r c : ℕ} (x : Fin r → Fin c → Fin 2) : Bool :=
  decide ((∀ i < r, ∀ j < c - 2, (get x i j, get x i (j + 1), get x i (j + 2)) ≠ (0, 0, 0) ∧ (get x i j, get x i (j + 1), get x i (j + 2)) ≠ (0, 1, 0)) ∧
    (∀ i < r - 2, ∀ j < c, (get x i j, get x (i + 1) j, get x (i + 2) j) ≠ (0, 0, 1) ∧ (get x i j, get x (i + 1) j, get x (i + 2) j) ≠ (0, 1, 1)))

/-- The number of n × 4 arrays with entries in `0..1` (`n` rows, `4` columns) avoiding the patterns. -/
def a (n : ℕ) : ℤ :=
  ((Finset.univ : Finset (Fin n → Fin 4 → Fin 2)).filter (fun x => avoids x)).card

end Problem


