-- Prove2me | Definitions.hex_da.hex_d5.Def_Sublemma_Rem_mo_331279
-- name    : Sublemma_Rem_mo_331279
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:24:04.805493+00:00
-- url     : https://prove2.me/theorems/dad57d5d-a5d5-53f2-accd-f0245706cff9
-- title:
--   Helpers for mo:331279
-- statement:
--   Lean definitions for Determinant formula for the number of lattice paths below a given path.
--
--   Source: https://mathoverflow.net/questions/331279
-- source:
--   https://mathoverflow.net/questions/331279

import Mathlib

set_option autoImplicit false

namespace Problem

/-- Binomial `binom(n, j - i + 1)` with the convention that it is `0` when `j - i + 1 < 0`. -/
def bin (n i j : ℕ) : ℕ := if i ≤ j + 1 then Nat.choose n (j + 1 - i) else 0

/-- The recalled formula holds for the endpoint `(k, a)` and every height sequence `lam`. -/
abbrev Formula (k a : ℕ) : Prop :=
  ∀ lam : Fin k → Fin (a + 1), (∀ i j, i ≤ j → lam i ≤ lam j) →
    (((Finset.univ.filter (fun mu : Fin k → Fin (a + 1) =>
        (∀ i j, i ≤ j → mu i ≤ mu j) ∧ ∀ i, mu i ≤ lam i)).card : ℕ) : ℤ) =
      Matrix.det (Matrix.of fun i j : Fin k => ((bin ((lam i : ℕ) + 1) i j : ℕ) : ℤ))

end Problem


