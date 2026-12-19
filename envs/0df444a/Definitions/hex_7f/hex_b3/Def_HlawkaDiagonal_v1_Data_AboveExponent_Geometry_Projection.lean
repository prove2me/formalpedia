-- Prove2me | Definitions.hex_7f.hex_b3.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Projection
-- name    : HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Projection
-- status  : Definition
-- author  : @savarin
-- created : 2026-12-15T08:36:27.034252+00:00
-- url     : https://prove2.me/theorems/7fb33901-9595-5e11-b17d-55829a65fb74
-- title:
--   Projection data and coordinate formulas
-- statement:
--   Nine original projection functions, with exact types and bodies; only namespace and known Mathlib import-path translations. No projection theorem is included.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Geometry/Projection.lean; Git blob 61b68ad7f9a660dc9cf93e480a094c6c28aa312c; source SHA-256 d840788f6e930f16f6aba9cc8726de925eb2dc606d693dcc563587c3566bbbf4; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Nine original projection functions, with exact types and bodies; only namespace and known Mathlib import-path translations. No projection theorem is included.

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
/-- The successor in the fixed order `(0,1,2)`. -/
def projectionNext (i : Fin 3) : Fin 3 := ![1, 2, 0] i

/-- The predecessor in the fixed order `(0,1,2)`. -/
def projectionPrev (i : Fin 3) : Fin 3 := ![2, 0, 1] i

/-- The reference row has one diagonal entry and two equal other entries. -/
noncomputable def projectionStar (u d : ℝ) (i m : Fin 3) : ℝ := if m = i then -d else u

/-- The diagonal projection vanishes on the reference row when `d = τ*u`. -/
noncomputable def projectionDiag (τ : ℝ) (e : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  e i + τ * (e (projectionNext i) + e (projectionPrev i)) / 2

noncomputable def projectionInputError (x : Fin 3 → Fin 3 → ℝ) (n : Fin 3 → ℝ)
    (u d : ℝ) (i m : Fin 3) : ℝ := x i m - n i * projectionStar u d i m

noncomputable def projectionTotal (x : Fin 3 → Fin 3 → ℝ) (m : Fin 3) : ℝ := ∑ i, x i m

noncomputable def projectionTotalError (x : Fin 3 → Fin 3 → ℝ) (a : ℝ) (m : Fin 3) : ℝ :=
  projectionTotal x m - a

noncomputable def projectionPairError (x : Fin 3 → Fin 3 → ℝ) (r : ℝ) (i m : Fin 3) : ℝ :=
  projectionTotal x m - x i m - r * (projectionTotal x i - x i i)

/-- One common coefficient pays both the sum and difference errors. -/
noncomputable def projectionCoefficient (D M cw : ℝ) : ℝ :=
  min (1 / (2 * D)) (1 / ((3 / 2) / cw + 2 / M))
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry


