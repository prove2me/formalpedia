-- Prove2me | Definitions.hex_34.hex_dd.Def_Sublemma_Rem_mo_162476
-- name    : Sublemma_Rem_mo_162476
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:23:42.081782+00:00
-- url     : https://prove2.me/theorems/34ddd5c2-12c7-55c3-be84-fd6e39257a46
-- title:
--   Helpers for mo:162476
-- statement:
--   Lean definitions for MathOverflow 162476: number cubes with consecutive line sums.
--
--   Source: https://mathoverflow.net/questions/162476
-- source:
--   https://mathoverflow.net/questions/162476

import Mathlib

set_option autoImplicit false

namespace Problem

/-- The 2 x 2 x 2 example of the question. -/
def cube : Fin 2 → Fin 2 → Fin 2 → ℤ :=
  ![![![0, 4], ![0, 6]], ![![1, 4], ![2, 5]]]

/-- Sum of the entries along the line in direction `d` through the fixed coordinates `u v`. -/
def lineSum : Fin 3 × Fin 2 × Fin 2 → ℤ
  | (d, u, v) => ∑ t : Fin 2,
      if d = 0 then cube t u v else if d = 1 then cube u t v else cube u v t

end Problem


