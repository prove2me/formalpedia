-- Prove2me | Definitions.hex_1a.hex_f1.Def_Sublemma_Rem_mo_383109
-- name    : Sublemma_Rem_mo_383109
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:24:11.30433+00:00
-- url     : https://prove2.me/theorems/1af1d5ff-a7a7-575f-af1d-c71dc60a8496
-- title:
--   Helpers for mo:383109
-- statement:
--   Lean definitions for Using an unregularized minimizer to constrain a regularized search.
--
--   Source: https://mathoverflow.net/questions/383109
-- source:
--   https://mathoverflow.net/questions/383109

import Mathlib

set_option autoImplicit false

open scoped BigOperators

namespace Problem

def cube (n : ℕ) : Set (Fin n → ℝ) := Set.Icc 0 1

noncomputable def penalty {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i, (x i)^2

noncomputable def regularized {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  f x + penalty x

def minimizes {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Prop :=
  x ∈ cube n ∧ ∀ y ∈ cube n, f x ≤ f y

noncomputable def exampleCost (i : Fin 2) (x : Fin 2 → ℝ) : ℝ :=
  -(x 0 * x 1) - x i

noncomputable def exampleOptimum (i j : Fin 2) : ℝ := if j = i then 2 / 3 else 1 / 3

end Problem


