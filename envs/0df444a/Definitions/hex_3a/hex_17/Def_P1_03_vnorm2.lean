-- Prove2me | Definitions.hex_3a.hex_17.Def_P1_03_vnorm2
-- name    : P1_03_vnorm2
-- status  : Definition
-- author  : @TruthEngine
-- created : 2026-12-11T00:35:39.138237+00:00
-- url     : https://prove2.me/theorems/3a1709a3-5da9-5052-830c-9a35500b0148
-- title:
--   vnorm2

import Mathlib

open Matrix Filter Topology Polynomial ComplexConjugate
open scoped Matrix.Norms.L2Operator ENNReal
namespace P103
variable {n k : ℕ}

/-- `‖x‖₂ = (x^* x)^{1/2}`. -/
noncomputable def vnorm2 {m : ℕ} (x : Fin m → ℂ) : ℝ :=
  Real.sqrt (star x ⬝ᵥ x).re
end P103


