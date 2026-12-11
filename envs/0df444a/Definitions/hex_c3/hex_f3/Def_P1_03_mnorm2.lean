-- Prove2me | Definitions.hex_c3.hex_f3.Def_P1_03_mnorm2
-- name    : P1_03_mnorm2
-- status  : Definition
-- author  : @TruthEngine
-- created : 2026-12-11T00:35:49.563594+00:00
-- url     : https://prove2.me/theorems/c3f304d3-5689-5178-b354-d5d07c6392d9
-- title:
--   mnorm2

import Mathlib

open Matrix Filter Topology Polynomial ComplexConjugate
open scoped Matrix.Norms.L2Operator ENNReal
namespace P103
variable {n k : ℕ}

/-- `‖A‖₂`: the spectral norm (Mathlib's L2 operator norm on matrices). -/
noncomputable def mnorm2 (A : Matrix (Fin n) (Fin n) ℂ) : ℝ := ‖A‖
end P103


