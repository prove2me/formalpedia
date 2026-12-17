-- Prove2me | Definitions.hex_19.hex_72.Def_Sublemma_Rem_oeis_a286048
-- name    : Sublemma_Rem_oeis_a286048
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:20:55.574155+00:00
-- url     : https://prove2.me/theorems/19726f27-8dad-5962-ac60-4b2e140d34b5
-- title:
--   Helpers for oeis:a286048
-- statement:
--   Lean definitions for A286048: 2n - a(n) is 0 or 1 for the positions of 1 in the {011->1}-transform of Thue-Morse.
--
--   Source: https://oeis.org/A286048
-- source:
--   https://oeis.org/A286048

import Mathlib

set_option autoImplicit false

namespace Problem

/-- The Thue-Morse word A010060 (offset 0). -/
def tm (n : ℕ) : ℕ := (Nat.digits 2 n).count 1 % 2

/-- The scan of StringReplace with the rule 011 -> 1 on the infinite word t: `pos k` is the
position of t at which the output letter k (from 0) is produced. -/
def pos : ℕ → ℕ
  | 0 => 0
  | k + 1 => if tm (pos k) = 0 ∧ tm (pos k + 1) = 1 ∧ tm (pos k + 2) = 1 then pos k + 3
      else pos k + 1

/-- A286046 (0-indexed): the k-th letter of the {011 -> 1}-transform of the Thue-Morse word. -/
def w (k : ℕ) : ℕ :=
  if tm (pos k) = 0 ∧ tm (pos k + 1) = 1 ∧ tm (pos k + 2) = 1 then 1 else tm (pos k)

/-- A286048(n): the position, counted from 1 as in the entry, of the n-th 1 of A286046. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun k => w k = 1) (n - 1) + 1

end Problem


