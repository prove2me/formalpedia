-- Prove2me | Definitions.hex_15.hex_8b.Def_Kakeya_Tube_Defs
-- name    : Kakeya_Tube_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T13:36:47.236254+00:00
-- url     : https://prove2.me/theorems/158b80c0-94bf-53d4-8295-40ddbb848330
-- title:
--   Tube — Kakeya definitions
-- statement:
--   Define planar rotation matrices and linear maps, the coordinate rectangle with half-length $1/2$ and normal half-width $h$, and the tube obtained by rotating and translating that rectangle.
-- source:
--   Supplied local Lean development `Kakeya/Tube.lean`. Exact source bytes are recorded in the private migration manifest. Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

/-
Kakeya/Tube.lean

Thin tubes in `ℝ² = Fin 2 → ℝ`: the rotation, the standard rectangle, the tube, its measure,
its containment in a strip, and (below) the two-tube intersection bound.
-/
import Mathlib

open scoped MeasureTheory ENNReal NNReal Topology
open MeasureTheory Set Topology

namespace Kakeya

/-- Clockwise rotation by `θ`, as the matrix `!![cos θ, sin θ; -sin θ, cos θ]`. -/
noncomputable def rotM (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ]

/-- The rotation as a linear map. -/
noncomputable def rotLin (θ : ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := (rotM θ).toLin'

/-- The standard rectangle: length `1` along the first axis, width `2h` along the second. -/
def rect (h : ℝ) : Set (Fin 2 → ℝ) := Icc ![-(1/2 : ℝ), -h] ![(1/2 : ℝ), h]

/-- The tube of length `1`, width `2h`, direction `θ`, centred at `a`. -/
def tube (h θ : ℝ) (a : Fin 2 → ℝ) : Set (Fin 2 → ℝ) :=
  (fun p => rotLin θ (p - a)) ⁻¹' rect h

end Kakeya


