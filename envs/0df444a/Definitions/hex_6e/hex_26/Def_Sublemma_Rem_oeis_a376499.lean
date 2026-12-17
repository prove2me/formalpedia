-- Prove2me | Definitions.hex_6e.hex_26.Def_Sublemma_Rem_oeis_a376499
-- name    : Sublemma_Rem_oeis_a376499
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:24:32.099136+00:00
-- url     : https://prove2.me/theorems/6e263725-8fc5-597e-aa4f-453cbd7d7270
-- title:
--   Helpers for oeis:a376499
-- statement:
--   Lean definitions for Integrality of the quotient array A376499.
--
--   Source: https://oeis.org/A376499
-- source:
--   https://oeis.org/A376499

import Mathlib

set_option autoImplicit false

namespace Problem

noncomputable def angle (n j : ℕ) : ℝ := 2*((j:ℝ)+1)*Real.pi/(2*n+1)

noncomputable def entry (n k : ℕ) : ℝ :=
  4^k * ∑ j ∈ Finset.range n, Real.sin (angle n j)^(2*k)

/- The array displayed in A376499 starts at row 1 and power 1. -/

end Problem


