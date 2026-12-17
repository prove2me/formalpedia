-- Prove2me | Definitions.hex_6a.hex_b9.Def_Sublemma_Rem_mo_278981
-- name    : Sublemma_Rem_mo_278981
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:23:58.115167+00:00
-- url     : https://prove2.me/theorems/6ab96464-e4b9-5396-9d27-98bf716c6ef0
-- title:
--   Helpers for mo:278981
-- statement:
--   Lean definitions for The determinant of the real form of a Hermitian matrix is the square of its determinant.
--
--   Source: https://mathoverflow.net/questions/278981
-- source:
--   https://mathoverflow.net/questions/278981

import Mathlib

set_option autoImplicit false

namespace Problem

/-- The real `2m × 2m` matrix obtained from a complex `m × m` matrix by replacing each entry
`a + b i` with the block `[[a, -b], [b, a]]`. -/
def Hreal {m : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℝ :=
  fun p q => ![![(H p.1 q.1).re, -(H p.1 q.1).im], ![(H p.1 q.1).im, (H p.1 q.1).re]] p.2 q.2

end Problem


