-- Prove2me | Definitions.hex_dc.hex_a9.Def_Sublemma_Rem_mo_390413
-- name    : Sublemma_Rem_mo_390413
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:24:10.859731+00:00
-- url     : https://prove2.me/theorems/dca9ff2b-28ab-5ed7-91c9-4230e414f106
-- title:
--   Helpers for mo:390413
-- statement:
--   Lean definitions for The number of pairings of `1, ..., 2m` with pairwise distinct differences is odd.
--
--   Source: https://mathoverflow.net/questions/390413
-- source:
--   https://mathoverflow.net/questions/390413

import Mathlib

set_option autoImplicit false

namespace Problem

/-- The difference `|a - b|` of an unordered pair `{a, b}` in `Fin n`. -/
def pairDiff (n : ℕ) : Sym2 (Fin n) → ℕ :=
  Sym2.lift ⟨fun a b => ((a : ℤ) - (b : ℤ)).natAbs, fun a b => by
    show ((a : ℤ) - (b : ℤ)).natAbs = ((b : ℤ) - (a : ℤ)).natAbs
    omega⟩

/-- `M` is a perfect pairing of `Fin n` (every element in exactly one pair, pairs of two distinct
elements) in which distinct pairs have distinct differences. -/
def IsDistinctDiffPairing (n : ℕ) (M : Finset (Sym2 (Fin n))) : Prop :=
  (∀ p ∈ M, ¬ p.IsDiag) ∧ (∀ x : Fin n, ∃! p, p ∈ M ∧ x ∈ p) ∧
    ∀ p ∈ M, ∀ q ∈ M, p ≠ q → pairDiff n p ≠ pairDiff n q

open Classical in
/-- The number `T(2m)` of such pairings of `{1, ..., 2m}`. -/
noncomputable def T (m : ℕ) : ℕ :=
  (Finset.univ.filter (fun M : Finset (Sym2 (Fin (2 * m))) => IsDistinctDiffPairing (2 * m) M)).card

end Problem


