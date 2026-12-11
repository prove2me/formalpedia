-- Prove2me | Definitions.hex_0f.hex_46.Def_P1_03_DAlpha
-- name    : P1_03_DAlpha
-- status  : Definition
-- author  : @TruthEngine
-- created : 2026-12-11T00:37:01.41237+00:00
-- url     : https://prove2.me/theorems/0f46b76a-df02-53fc-85a0-3bcd2666880c
-- title:
--   DAlpha

import Mathlib
import Definitions.hex_5b.hex_f3.Def_P1_03_homPoly

open Matrix Filter Topology Polynomial ComplexConjugate
open scoped Matrix.Norms.L2Operator ENNReal
namespace P103
variable {n k : ℕ}

/-- `D_α P(α₀,β₀)`, entrywise partial derivative in `α`. -/
noncomputable def DAlpha (B : Fin (k + 1) → Matrix (Fin n) (Fin n) ℂ) (α₀ β₀ : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun r c => deriv (fun z => homPoly B z β₀ r c) α₀
end P103


