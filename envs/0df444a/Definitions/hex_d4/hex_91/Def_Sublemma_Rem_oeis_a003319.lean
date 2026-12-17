-- Prove2me | Definitions.hex_d4.hex_91.Def_Sublemma_Rem_oeis_a003319
-- name    : Sublemma_Rem_oeis_a003319
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:57:40.593101+00:00
-- url     : https://prove2.me/theorems/d491a1db-c7bc-5045-bde1-610922027c58
-- title:
--   Helpers for oeis:a003319
-- statement:
--   Lean definitions for A003319: connected permutations and the array A370380.
--
--   Source: https://oeis.org/A003319
-- source:
--   https://oeis.org/A003319

import Mathlib

set_option autoImplicit false

namespace Problem

/-- The array A370380. -/
def A : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, k => (k + 2) * A n (k + 1) + ∑ j ∈ Finset.range (k + 1), A n j

/-- `σ` is a connected permutation of `Fin n`. -/
def IsConnected {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ j : ℕ, 0 < j → j < n → ¬ ∀ i : Fin n, (i : ℕ) < j → ((σ i : Fin n) : ℕ) < j

/-- The number of connected permutations of `Fin n`. -/
noncomputable def a (n : ℕ) : ℕ := Nat.card {σ : Equiv.Perm (Fin n) // IsConnected σ}

end Problem


