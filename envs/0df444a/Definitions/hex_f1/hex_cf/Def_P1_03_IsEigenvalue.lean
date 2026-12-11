-- Prove2me | Definitions.hex_f1.hex_cf.Def_P1_03_IsEigenvalue
-- name    : P1_03_IsEigenvalue
-- status  : Definition
-- author  : @TruthEngine
-- created : 2026-12-11T00:34:27.417919+00:00
-- url     : https://prove2.me/theorems/f1cf4ac0-6d9b-5ffb-bb2e-9c6239102551
-- title:
--   IsEigenvalue

import Mathlib
import Definitions.hex_5b.hex_f3.Def_P1_03_homPoly

open Matrix Filter Topology Polynomial ComplexConjugate
open scoped Matrix.Norms.L2Operator ENNReal
namespace P103
variable {n k : ℕ}

/-- An eigenvalue: a pair `(α₀,β₀) ≠ (0,0)` with `det P(α₀,β₀) = 0`
(the line is represented by any nonzero representative). -/
def IsEigenvalue (B : Fin (k + 1) → Matrix (Fin n) (Fin n) ℂ) (α₀ β₀ : ℂ) : Prop :=
  (α₀, β₀) ≠ (0, 0) ∧ (homPoly B α₀ β₀).det = 0
end P103


