-- Prove2me | Definitions.hex_e8.hex_e9.Def_P1_03_DBeta
-- name    : P1_03_DBeta
-- status  : Definition
-- author  : @TruthEngine
-- created : 2026-12-11T00:37:22.280692+00:00
-- url     : https://prove2.me/theorems/e8e9c260-55b8-5327-8a9a-3d4b30740b4c
-- title:
--   DBeta

import Mathlib
import Definitions.hex_5b.hex_f3.Def_P1_03_homPoly

open Matrix Filter Topology Polynomial ComplexConjugate
open scoped Matrix.Norms.L2Operator ENNReal
namespace P103
variable {n k : ℕ}

/-- `D_β P(α₀,β₀)`, entrywise partial derivative in `β`. -/
noncomputable def DBeta (B : Fin (k + 1) → Matrix (Fin n) (Fin n) ℂ) (α₀ β₀ : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun r c => deriv (fun z => homPoly B α₀ z r c) β₀
end P103


