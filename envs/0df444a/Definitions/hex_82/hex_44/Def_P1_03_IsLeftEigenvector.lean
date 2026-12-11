-- Prove2me | Definitions.hex_82.hex_44.Def_P1_03_IsLeftEigenvector
-- name    : P1_03_IsLeftEigenvector
-- status  : Definition
-- author  : @TruthEngine
-- created : 2026-12-11T00:34:57.509513+00:00
-- url     : https://prove2.me/theorems/8244b885-e054-565a-9563-eed53cd3a62a
-- title:
--   IsLeftEigenvector

import Mathlib
import Definitions.hex_5b.hex_f3.Def_P1_03_homPoly

open Matrix Filter Topology Polynomial ComplexConjugate
open scoped Matrix.Norms.L2Operator ENNReal
namespace P103
variable {n k : ℕ}

/-- Left eigenvector: `y ≠ 0` and `y^* P(α₀,β₀) = 0`. -/
def IsLeftEigenvector (B : Fin (k + 1) → Matrix (Fin n) (Fin n) ℂ) (α₀ β₀ : ℂ)
    (y : Fin n → ℂ) : Prop :=
  y ≠ 0 ∧ star y ᵥ* homPoly B α₀ β₀ = 0
end P103


