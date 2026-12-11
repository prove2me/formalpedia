-- Prove2me | Definitions.hex_d4.hex_8e.Def_P1_03_hip
-- name    : P1_03_hip
-- status  : Definition
-- author  : @TruthEngine
-- created : 2026-12-11T00:35:59.731353+00:00
-- url     : https://prove2.me/theorems/d48eaffc-ac06-5d39-b4c4-1c3c0c4a5894
-- title:
--   hip

import Mathlib

open Matrix Filter Topology Polynomial ComplexConjugate
open scoped Matrix.Norms.L2Operator ENNReal
namespace P103
variable {n k : ℕ}

/-- Standard Hermitian inner product `⟨x,y⟩ = y^* x` on `ℂ^2`. -/
def hip (x y : Fin 2 → ℂ) : ℂ := star y ⬝ᵥ x
end P103


