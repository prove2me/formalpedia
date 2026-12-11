-- Prove2me | Definitions.hex_1e.hex_bd.Def_P1_03_IsRegularHom
-- name    : P1_03_IsRegularHom
-- status  : Definition
-- author  : @TruthEngine
-- created : 2026-12-11T00:34:05.893146+00:00
-- url     : https://prove2.me/theorems/1ebd27c8-fed6-50c5-8ab6-7afedee76ed0
-- title:
--   IsRegularHom

import Mathlib
import Definitions.hex_5b.hex_f3.Def_P1_03_homPoly

open Matrix Filter Topology Polynomial ComplexConjugate
open scoped Matrix.Norms.L2Operator ENNReal
namespace P103
variable {n k : ℕ}

/-- Regular: `det P(α,β)` is not identically zero. -/
def IsRegularHom (B : Fin (k + 1) → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ¬ ∀ α β : ℂ, (homPoly B α β).det = 0
end P103


