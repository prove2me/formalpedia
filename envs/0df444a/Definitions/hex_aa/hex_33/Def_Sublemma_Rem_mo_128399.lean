-- Prove2me | Definitions.hex_aa.hex_33.Def_Sublemma_Rem_mo_128399
-- name    : Sublemma_Rem_mo_128399
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:23:34.603272+00:00
-- url     : https://prove2.me/theorems/aa33c4ee-90d1-52f3-8403-2adffe68e9fd
-- title:
--   Helpers for mo:128399
-- statement:
--   Lean definitions for Global maximum of non-concave function.
--
--   Source: https://mathoverflow.net/questions/128399
-- source:
--   https://mathoverflow.net/questions/128399

import Mathlib

set_option autoImplicit false

namespace Problem

/-- The function `f_1` of the question (six variables). -/
noncomputable def f1 (x : Fin 6 → ℝ) : ℝ :=
  x 0 / (1 + x 0 - x 5) + x 1 / (1 + x 1 - x 4) + x 2 / (1 + x 2 - x 3)
    + x 3 / (1 + x 3 - x 2) + x 4 / (1 + x 4 - x 1) + x 5 / (1 + x 5 - x 0)

/-- The function `f_2` of the question (ten variables). -/
noncomputable def f2 (x : Fin 10 → ℝ) : ℝ :=
  (x 0 + x 1 + x 2) / (1 + x 0 + x 1 + x 2 - x 9)
    + (x 0 + x 3 + x 4) / (1 + x 0 + x 3 + x 4 - x 8)
    + (x 1 + x 3 + x 5) / (1 + x 1 + x 3 + x 5 - x 7)
    + (x 2 + x 4 + x 5) / (1 + x 2 + x 4 + x 5 - x 6)
    + (x 0 + x 6 + x 7) / (1 + x 0 + x 6 + x 7 - x 5)
    + (x 1 + x 6 + x 8) / (1 + x 1 + x 6 + x 8 - x 4)
    + (x 2 + x 7 + x 8) / (1 + x 2 + x 7 + x 8 - x 3)
    + (x 3 + x 6 + x 9) / (1 + x 3 + x 6 + x 9 - x 2)
    + (x 4 + x 7 + x 9) / (1 + x 4 + x 7 + x 9 - x 1)
    + (x 5 + x 8 + x 9) / (1 + x 5 + x 8 + x 9 - x 0)

/-- The function `f_3` of the question (ten variables). -/
noncomputable def f3 (x : Fin 10 → ℝ) : ℝ :=
  x 0 / (1 + x 0 - (x 7 + x 8 + x 9)) + x 1 / (1 + x 1 - (x 5 + x 6 + x 9))
    + x 2 / (1 + x 2 - (x 4 + x 6 + x 8)) + x 3 / (1 + x 3 - (x 4 + x 5 + x 7))
    + x 4 / (1 + x 4 - (x 2 + x 3 + x 9)) + x 5 / (1 + x 5 - (x 1 + x 3 + x 8))
    + x 6 / (1 + x 6 - (x 1 + x 2 + x 7)) + x 7 / (1 + x 7 - (x 0 + x 3 + x 6))
    + x 8 / (1 + x 8 - (x 0 + x 2 + x 5)) + x 9 / (1 + x 9 - (x 0 + x 1 + x 4))

end Problem


