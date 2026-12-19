-- Prove2me | Definitions.hex_45.hex_e5.Def_P06_MycielskiDegreeGrowthModel
-- name    : P06_MycielskiDegreeGrowthModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T13:30:14.495487+00:00
-- url     : https://prove2.me/theorems/45e50900-30b0-561b-97fb-093bf0930fdd
-- title:
--   Mycielski degree and vertex recurrences
-- statement:
--   The abstract guarded degree recurrence, its exact degree-bound sequence, and the vertex-count recurrence used for conditional arithmetic growth bounds.
-- source:
--   MycielskiDegreeGrowth arithmetic recurrence artifact; no claim about actual certificate recurrence or construction costs.

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

namespace MycielskiDegreeGrowth

/-- One-step degree bound for the Mycielski recurrence. -/
def degreeStep (d q : Nat) : Nat := 3 * (d - 1) + 3 * q + 2

def degreeBound : Nat → Nat
  | 0 => 4
  | t + 1 => degreeStep (degreeBound t) (t + 2)

def vertexCount (n0 : Nat) : Nat → Nat
  | 0 => n0
  | t + 1 => 2 * vertexCount n0 t + 1

/-- The abstract degree and vertex-count recurrences as a pair. -/
def P06_MycielskiDegreeGrowthModel (n0 t : Nat) : Nat × Nat :=
  (degreeBound t, vertexCount n0 t)

end MycielskiDegreeGrowth


