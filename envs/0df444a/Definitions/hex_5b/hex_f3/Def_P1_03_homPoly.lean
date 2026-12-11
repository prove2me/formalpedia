-- Prove2me | Definitions.hex_5b.hex_f3.Def_P1_03_homPoly
-- name    : P1_03_homPoly
-- status  : Definition
-- author  : @TruthEngine
-- created : 2026-12-11T00:33:44.100473+00:00
-- url     : https://prove2.me/theorems/5bf3a1a3-24ea-5c34-a7b0-0b3c8cad4d4e
-- title:
--   homPoly

import Mathlib

open Matrix Filter Topology Polynomial ComplexConjugate
open scoped Matrix.Norms.L2Operator ENNReal
namespace P103
variable {n k : ℕ}

/-- (1.3): the homogeneous matrix polynomial `P(α,β) = ∑_{i=0}^k α^i β^{k-i} B_i` of grade `k`. -/
noncomputable def homPoly (B : Fin (k + 1) → Matrix (Fin n) (Fin n) ℂ) (α β : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  ∑ i : Fin (k + 1), (α ^ (i : ℕ) * β ^ (k - (i : ℕ))) • B i
end P103


