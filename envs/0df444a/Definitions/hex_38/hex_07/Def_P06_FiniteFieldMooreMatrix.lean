-- Prove2me | Definitions.hex_38.hex_07.Def_P06_FiniteFieldMooreMatrix
-- name    : P06_FiniteFieldMooreMatrix
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T16:03:46.104817+00:00
-- url     : https://prove2.me/theorems/38071b05-7e1a-5e69-98fe-9b4de89728c1
-- title:
--   Moore matrix of a finite field basis
-- statement:
--   The matrix with entry b(j) raised to |K|^i for a finite extension E/K and a K-basis indexed by Fin (finrank K E).
-- source:
--   P06-02:20261218T073321Z:01 (nonvanishing of the Frobenius matrix in the affine norm argument)

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.LinearIndependent.Basic

noncomputable section

/-- Moore matrix of a finite-field basis under successive Frobenius powers. -/
def P06_FiniteFieldMooreMatrix (K E : Type) [Field K] [Fintype K] [Field E]
    [Finite E] [Algebra K E]
    (b : Module.Basis (Fin (Module.finrank K E)) K E) :
    Matrix (Fin (Module.finrank K E)) (Fin (Module.finrank K E)) E :=
  Matrix.of fun i j => (b j) ^ (Fintype.card K ^ i.val)


