-- Prove2me | Definitions.hex_59.hex_9e.Def_P1_03_IsRightEigenvector
-- name    : P1_03_IsRightEigenvector
-- status  : Definition
-- author  : @TruthEngine
-- created : 2026-12-11T00:34:48.349581+00:00
-- url     : https://prove2.me/theorems/599e0a22-3944-5b3b-8157-5d1335d36146
-- title:
--   IsRightEigenvector

import Mathlib
import Definitions.hex_5b.hex_f3.Def_P1_03_homPoly

open Matrix Filter Topology Polynomial ComplexConjugate
open scoped Matrix.Norms.L2Operator ENNReal
namespace P103
variable {n k : ℕ}

/-- Right eigenvector: `x ≠ 0` and `P(α₀,β₀) x = 0`. -/
def IsRightEigenvector (B : Fin (k + 1) → Matrix (Fin n) (Fin n) ℂ) (α₀ β₀ : ℂ)
    (x : Fin n → ℂ) : Prop :=
  x ≠ 0 ∧ homPoly B α₀ β₀ *ᵥ x = 0
end P103


