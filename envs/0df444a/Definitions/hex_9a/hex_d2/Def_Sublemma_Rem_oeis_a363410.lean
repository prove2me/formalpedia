-- Prove2me | Definitions.hex_9a.hex_d2.Def_Sublemma_Rem_oeis_a363410
-- name    : Sublemma_Rem_oeis_a363410
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:23:59.034937+00:00
-- url     : https://prove2.me/theorems/9ad27ad5-5487-585e-9311-cacf7bdcef3d
-- title:
--   Helpers for oeis:a363410
-- statement:
--   Lean definitions for A363410: a(n) = 1/sqrt(2) * the imaginary part of Product_{k = 1..n} (1 + k*sqrt(-2))..
--
--   Source: https://oeis.org/A363410 (Peter Bala)
-- source:
--   https://oeis.org/A363410 (Peter Bala)

import Mathlib

set_option autoImplicit false

namespace Problem

/-- A363410: `a n = (1 / sqrt 2) * Im (∏_{k=1..n} (1 + k * sqrt(-2)))`, with `sqrt(-2) = i * sqrt 2`. -/
noncomputable def a (n : ℕ) : ℝ :=
  (∏ k ∈ Finset.Icc 1 n, (1 + (k : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) * Complex.I)).im / Real.sqrt 2

end Problem


