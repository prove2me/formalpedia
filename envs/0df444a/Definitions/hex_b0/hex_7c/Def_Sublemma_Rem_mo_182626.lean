-- Prove2me | Definitions.hex_b0.hex_7c.Def_Sublemma_Rem_mo_182626
-- name    : Sublemma_Rem_mo_182626
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:23:44.880076+00:00
-- url     : https://prove2.me/theorems/b07c57bd-1c29-592d-a28e-df7d98f2b2ae
-- title:
--   Helpers for mo:182626
-- statement:
--   Lean definitions for Hankel matrix commuting with a Jacobi matrix.
--
--   Source: https://mathoverflow.net/questions/182626
-- source:
--   https://mathoverflow.net/questions/182626

import Mathlib

set_option autoImplicit false

namespace Problem

/-- The Hankel matrix `H_{i,j} = 1/(q+i+j-1)`. -/
noncomputable def H (q : ℂ) (i j : ℕ) : ℂ := 1 / (q + i + j - 1)

/-- The Jacobi matrix with diagonal `2n(q+n-1)` and off-diagonal entries `-n(q+n)`. -/
noncomputable def T (q : ℂ) (i j : ℕ) : ℂ :=
  if i = j then 2 * i * (q + i - 1)
  else if j = i + 1 then -(i * (q + i))
  else if i = j + 1 then -(j * (q + j))
  else 0

end Problem


