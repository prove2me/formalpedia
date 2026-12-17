-- Prove2me | Definitions.hex_23.hex_e5.Def_Sublemma_Rem_mo_393440
-- name    : Sublemma_Rem_mo_393440
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:24:11.945676+00:00
-- url     : https://prove2.me/theorems/23e56327-4dd6-50c7-b27b-2590cef85b64
-- title:
--   Helpers for mo:393440
-- statement:
--   Lean definitions for Symbol sets of contiguous substrings of a string using every symbol.
--
--   Source: https://mathoverflow.net/questions/393440
-- source:
--   https://mathoverflow.net/questions/393440

import Mathlib

set_option autoImplicit false

namespace Problem

/-- The set of symbol sets of contiguous substrings `s[i..j)` (`0 ≤ i ≤ j ≤ n`, empty one included). -/
def subsets {m n : ℕ} (s : Fin n → Fin m) : Finset (Finset (Fin m)) :=
  ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun p => p.1 ≤ p.2).image fun p =>
    Finset.univ.filter fun a : Fin m => ∃ k : Fin n, p.1 ≤ k.val ∧ k.val < p.2 ∧ s k = a

/-- The maximum image size over strings using each of the `m` symbols at least once. -/
def best (m n : ℕ) : ℕ :=
  (Finset.univ.filter fun s : Fin n → Fin m => ∀ a : Fin m, ∃ k, s k = a).sup
    fun s => (subsets s).card

end Problem


