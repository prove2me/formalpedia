-- Prove2me | Definitions.hex_58.hex_37.Def_Sublemma_Rem_mse_511378
-- name    : Sublemma_Rem_mse_511378
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:56:13.859629+00:00
-- url     : https://prove2.me/theorems/583753fb-a8b0-58b9-b3ac-6cd6881042f3
-- title:
--   Helpers for mse:511378
-- statement:
--   Lean definitions for A finite denominator exclusion for ζ(3).
--
--   Source: https://math.stackexchange.com/questions/511378
-- source:
--   https://math.stackexchange.com/questions/511378

import Mathlib

set_option autoImplicit false

namespace Problem

noncomputable def zetaThree : ℝ := ∑' n : ℕ, 1/((n:ℝ)+1)^3

end Problem


