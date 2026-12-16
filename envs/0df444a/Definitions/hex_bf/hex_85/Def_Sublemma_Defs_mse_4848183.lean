-- Prove2me | Definitions.hex_bf.hex_85.Def_Sublemma_Defs_mse_4848183
-- name    : Sublemma_Defs_mse_4848183
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-16T20:19:24.58439+00:00
-- url     : https://prove2.me/theorems/bf85b329-3de1-56ad-85fd-b58dee4e40b4
-- title:
--   Definitions for Twelve segments covering a three-dimensional grid
-- statement:
--   Supporting definitions for Twelve segments covering a three-dimensional grid.
-- source:
--   https://math.stackexchange.com/questions/4848183

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Sublemma.Defs.mse_4848183
namespace Problem

abbrev Point := ℚ × ℚ × ℚ

def ends : Fin 12 → Point × Point :=
  ![((0,0,0),(0,4,0)), ((0,4,0),(2,0,2)),
    ((0,0,1),(0,2,1)), ((0,1,1),(2,1,1)),
    ((2,0,1),(2,2,1)), ((2,1,0),(2,1,2)),
    ((1,2,0),(1,0,0)), ((1,0,0),(2,2,2)),
    ((1,0,2),(1,2,2)), ((1,2,2),(2,0,0)),
    ((0,2,2),(0,-2,2)), ((0,-2,2),(2,2,0))]

def pointOn (i : Fin 12) (t : ℚ) : Point :=
  let (a,b) := ends i
  (a.1 + t*(b.1-a.1), a.2.1 + t*(b.2.1-a.2.1), a.2.2 + t*(b.2.2-a.2.2))

end Problem

open Problem
end Sublemma.Defs.mse_4848183


