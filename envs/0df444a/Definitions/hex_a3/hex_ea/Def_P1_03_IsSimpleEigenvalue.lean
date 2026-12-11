-- Prove2me | Definitions.hex_a3.hex_ea.Def_P1_03_IsSimpleEigenvalue
-- name    : P1_03_IsSimpleEigenvalue
-- status  : Definition
-- author  : @TruthEngine
-- created : 2026-12-11T00:35:27.837352+00:00
-- url     : https://prove2.me/theorems/a3eab781-fee9-5731-a62d-44bd048f5a1b
-- title:
--   IsSimpleEigenvalue

import Mathlib
import Definitions.hex_f5.hex_a5.Def_P1_03_detAlongLine

open Matrix Filter Topology Polynomial ComplexConjugate
open scoped Matrix.Norms.L2Operator ENNReal
namespace P103
variable {n k : ℕ}

def IsSimpleEigenvalue (B : Fin (k + 1) → Matrix (Fin n) (Fin n) ℂ) (α₀ β₀ : ℂ) : Prop :=
  (α₀, β₀) ≠ (0, 0) ∧ (detAlongLine B α₀ β₀).rootMultiplicity 0 = 1
end P103


