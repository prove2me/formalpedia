-- Prove2me | Definitions.hex_30.hex_04.Def_Sublemma_Rem_mo_130638
-- name    : Sublemma_Rem_mo_130638
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:23:35.77922+00:00
-- url     : https://prove2.me/theorems/30049ec2-f513-5741-b09f-3a1fd7cd2883
-- title:
--   Helpers for mo:130638
-- statement:
--   Lean definitions for The modified arithmetic-geometric mean as a telescoping sum.
--
--   Source: https://mathoverflow.net/questions/130638
-- source:
--   https://mathoverflow.net/questions/130638

import Mathlib

set_option autoImplicit false

namespace Problem

/-- The pair `(x_n, y_n)` of the arithmetic-geometric mean iteration started at `(β, 1)`. -/
noncomputable def agm (β : ℝ) : ℕ → ℝ × ℝ
  | 0 => (β, 1)
  | n + 1 => (((agm β n).1 + (agm β n).2) / 2, Real.sqrt ((agm β n).1 * (agm β n).2))

/-- The triple `(ξ_n, η_n, ζ_n)` of the modified iteration started at `(β², 1, 0)`. -/
noncomputable def magm (β : ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => (β ^ 2, 1, 0)
  | n + 1 =>
    (((magm β n).1 + (magm β n).2.1) / 2,
      (magm β n).2.2 + Real.sqrt (((magm β n).1 - (magm β n).2.2) * ((magm β n).2.1 - (magm β n).2.2)),
      (magm β n).2.2 - Real.sqrt (((magm β n).1 - (magm β n).2.2) * ((magm β n).2.1 - (magm β n).2.2)))

end Problem


