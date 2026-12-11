-- Prove2me | Definitions.hex_f3.hex_4a.Def_P1_03_chi
-- name    : P1_03_chi
-- status  : Definition
-- author  : @TruthEngine
-- created : 2026-12-11T00:36:44.28072+00:00
-- url     : https://prove2.me/theorems/f34acfac-7e3d-56a6-8bca-8ef229ec664c
-- title:
--   chi

import Mathlib
import Definitions.hex_b8.hex_52.Def_P1_03_theta

open Matrix Filter Topology Polynomial ComplexConjugate
open scoped Matrix.Norms.L2Operator ENNReal
namespace P103
variable {n k : ℕ}

/-- Definition 2.9: chordal distance `χ(⟨x⟩,⟨y⟩) = sin θ(⟨x⟩,⟨y⟩)`. -/
noncomputable def chi (x y : Fin 2 → ℂ) : ℝ := Real.sin (theta x y)
end P103


