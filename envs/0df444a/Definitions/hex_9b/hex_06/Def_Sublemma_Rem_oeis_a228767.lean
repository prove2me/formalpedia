-- Prove2me | Definitions.hex_9b.hex_06.Def_Sublemma_Rem_oeis_a228767
-- name    : Sublemma_Rem_oeis_a228767
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:17:37.661218+00:00
-- url     : https://prove2.me/theorems/9b063fa7-2ee3-5e03-93be-e6246efe1ce8
-- title:
--   Helpers for oeis:a228767
-- statement:
--   Lean definitions for Odd-indexed terms of the Bernoulli-polynomial transform in OEIS A228767.
--
--   Source: https://oeis.org/A228767
-- source:
--   https://oeis.org/A228767

import Mathlib

set_option autoImplicit false

namespace Problem

noncomputable def input (k : ℕ) : ℚ :=
  (-1 : ℚ)^k * ((Polynomial.bernoulli k).eval 1 + (Polynomial.bernoulli k).eval 2) / 2

noncomputable def transformed (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n+1), (-1 : ℚ)^(n-k) * (n.choose k : ℚ) * input k

noncomputable def term : ℕ → ℚ
  | 0 => 0
  | k+1 => transformed (2*k+1)

open PowerSeries

end Problem


