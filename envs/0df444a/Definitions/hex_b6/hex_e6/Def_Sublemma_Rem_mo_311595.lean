-- Prove2me | Definitions.hex_b6.hex_e6.Def_Sublemma_Rem_mo_311595
-- name    : Sublemma_Rem_mo_311595
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:24:02.606177+00:00
-- url     : https://prove2.me/theorems/b6e6561b-cfaa-5ded-87b7-264987ad4c26
-- title:
--   Helpers for mo:311595
-- statement:
--   Lean definitions for The explicit 2x2 example in an SDP conjecture.
--
--   Source: https://mathoverflow.net/questions/311595
-- source:
--   https://mathoverflow.net/questions/311595

import Mathlib

set_option autoImplicit false

namespace Problem

/-- The matrix `A` of the example. -/
noncomputable def A : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-1, (Real.sqrt 3 + 2) / 2; (Real.sqrt 3 - 2) / 2, 0]

/-- The matrix `X` of the example. -/
noncomputable def X : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / 2, 0; 0, -((Real.sqrt 3 - 2) / (2 * (Real.sqrt 3 + 2)))]

end Problem


