-- Prove2me | Definitions.hex_f6.hex_d7.Def_Sublemma_Defs_oeis_a178791
-- name    : Sublemma_Defs_oeis_a178791
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-16T20:19:27.98159+00:00
-- url     : https://prove2.me/theorems/f6d7df85-4638-56b4-aa8f-d4ec33f20e2e
-- title:
--   Definitions for A178791 and an alternating Apéry congruence
-- statement:
--   Supporting definitions for A178791 and an alternating Apéry congruence.
-- source:
--   https://oeis.org/A178791

import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Data.Nat.Choose.Basic

set_option autoImplicit false

namespace Sublemma.Defs.oeis_a178791
namespace Problem

def aperyA (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), ((n.choose k) ^ 2 * ((n + k).choose k) ^ 2 : ℤ)

def weightedSum (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range n, (2 * (k : ℤ) + 1) * (-1) ^ k * aperyA k

def a (n : ℕ) : ℤ :=
  weightedSum n / n

def altSum (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range n, (-1) ^ k * aperyA k

end Problem

open Problem
end Sublemma.Defs.oeis_a178791


