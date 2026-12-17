-- Prove2me | Definitions.hex_f5.hex_88.Def_Sublemma_Rem_mo_408581
-- name    : Sublemma_Rem_mo_408581
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:24:13.982279+00:00
-- url     : https://prove2.me/theorems/f588f7e9-c1d3-5938-b33c-66fd93b30c59
-- title:
--   Helpers for mo:408581
-- statement:
--   Lean definitions for A determinant formula for the plane-partition product r_k(x).
--
--   Source: https://mathoverflow.net/questions/408581
-- source:
--   https://mathoverflow.net/questions/408581

import Mathlib

set_option autoImplicit false

namespace Problem

/-- `r_k(x) = prod_{j=1}^k ((x+j)/j)^(min j (k-j))`. -/
def r (k x : ℕ) : ℚ :=
  ∏ j ∈ Finset.Icc 1 k, (((x : ℚ) + j) / j) ^ (min j (k - j))

/-- The determinant of the matrix `(binom(x + floor(k/2) + i + j, floor(k/2) + j))`,
`0 <= i, j <= floor((k-1)/2)`. -/
def D (k x : ℕ) : ℚ :=
  Matrix.det (Matrix.of fun i j : Fin ((k - 1) / 2 + 1) =>
    ((Nat.choose (x + k / 2 + (i : ℕ) + (j : ℕ)) (k / 2 + (j : ℕ)) : ℕ) : ℚ))

end Problem


