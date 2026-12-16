-- Prove2me | Definitions.hex_28.hex_2c.Def_Sublemma_Defs_mo_346962
-- name    : Sublemma_Defs_mo_346962
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-16T20:19:48.096641+00:00
-- url     : https://prove2.me/theorems/282c23a4-513b-5c51-85af-876768a0ca66
-- title:
--   Definitions for A quarter-turn cannot be similar to a real symmetric matrix
-- statement:
--   Supporting definitions for A quarter-turn cannot be similar to a real symmetric matrix.
-- source:
--   https://mathoverflow.net/questions/346962

import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Sublemma.Defs.mo_346962
namespace Problem

def T : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

end Problem

open Problem
end Sublemma.Defs.mo_346962


