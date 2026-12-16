-- Prove2me | Definitions.hex_d4.hex_70.Def_Sublemma_Defs_mse_2076778
-- name    : Sublemma_Defs_mse_2076778
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-16T20:19:53.360397+00:00
-- url     : https://prove2.me/theorems/d470eb61-343b-5793-9ee5-bf6d7fb887b9
-- title:
--   Definitions for Tiling the integer lattice by five-cell translates
-- statement:
--   Supporting definitions for Tiling the integer lattice by five-cell translates.
-- source:
--   https://math.stackexchange.com/questions/2076778

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Sublemma.Defs.mse_2076778
namespace Problem

def cell : Fin 5 → ℤ × ℤ :=
  ![(0,0),(1,0),(2,0),(0,1),(1,1)]

def place (r : Fin 5) (i j : ℤ) : ℤ × ℤ :=
  ((cell r).1 + 2*i-j, (cell r).2 + i+2*j)

end Problem

open Problem
end Sublemma.Defs.mse_2076778


