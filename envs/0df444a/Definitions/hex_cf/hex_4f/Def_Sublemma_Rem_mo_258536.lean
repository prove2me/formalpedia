-- Prove2me | Definitions.hex_cf.hex_4f.Def_Sublemma_Rem_mo_258536
-- name    : Sublemma_Rem_mo_258536
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:24:13.491652+00:00
-- url     : https://prove2.me/theorems/cf4f17c3-86ff-5196-9ee9-0d8283d76078
-- title:
--   Helpers for mo:258536
-- statement:
--   Lean definitions for The Kasteleyn-Temperley-Fisher numbers K_r(n): the stated example K_1(n) = 1.
--
--   Source: https://mathoverflow.net/questions/258536
-- source:
--   https://mathoverflow.net/questions/258536

import Mathlib

set_option autoImplicit false

namespace Problem

/-- `K_r(n)`: the product over all `(l_1, ..., l_r) ∈ {1..n}^r` of
`4 cos²(π l_1/(2n+1)) + ... + 4 cos²(π l_r/(2n+1))`. -/
noncomputable def K (r n : ℕ) : ℝ :=
  ∏ l ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 n),
    ∑ j : Fin r, 4 * Real.cos (Real.pi * (l j : ℝ) / (2 * n + 1)) ^ 2

end Problem


