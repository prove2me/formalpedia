-- Prove2me | Definitions.hex_71.hex_e2.Def_Golovanov2026ParallelSum_Defs
-- name    : Golovanov2026ParallelSum_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:39:37.646869+00:00
-- url     : https://prove2.me/theorems/71e2d333-1471-5be9-9b8b-f729730301d3
-- title:
--   Parallel sum Par(N, C) = N (N + C)^-1 C, matrix units, regular nilpotents, nilpotent residues
-- statement:
--   parallelSum N C = N * (N + C)^-1 * C for square matrices over a commutative ring (Mathlib's Matrix.inv, which is 0 for a singular matrix, so every statement assumes N + C invertible); E i j = the matrix unit with a single 1 in row i, column j (indices start at 0); IsRegularNilpotent A means A^m = 0 and A^(m-1) != 0 for an m x m matrix A; IsNilpotentResidue T means T = Par(N, C) for some nilpotent N, C with N + C invertible.
-- source:
--   Y. Golovanov, Parallel sums of nilpotent elements: exact realization and structured eigenvalue splitting, arXiv:2611.33877 (2026), Section 1 (definition of the parallel sum), Section 2 (notation, matrix units)

import Mathlib

/-!
# Definitions for Golovanov (2026), parallel sums of nilpotent elements

Y. Golovanov, "Parallel sums of nilpotent elements: exact realization and structured eigenvalue
splitting", arXiv:2611.33877 (2026).

For square matrices `N, C` over a commutative ring with `N + C` invertible, the (raw) parallel sum
is `Par(N, C) = N (N + C)⁻¹ C`. Matrix inversion is Mathlib's `Matrix.inv` (`Ring.inverse` of the
determinant times the adjugate); every statement using `parallelSum` also assumes `IsUnit (N + C)`,
so this is the ordinary inverse. Statements over a noncommutative coefficient ring write the inverse
of the sum as an explicit two-sided inverse instead.

`E i j` is the matrix unit with a single `1` in row `i`, column `j`. Rows and columns are indexed by
`Fin m`, so the paper's index `k` is `k - 1` here.
-/

namespace Golovanov2026ParallelSum

open Matrix

/-- The parallel sum `Par(N, C) = N (N + C)⁻¹ C` of two square matrices. -/
noncomputable def parallelSum {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (N C : Matrix n n R) : Matrix n n R :=
  N * (N + C)⁻¹ * C

/-- The matrix unit `E i j`: entry `1` at `(i, j)`, `0` elsewhere. -/
def E {n R : Type*} [DecidableEq n] [Zero R] [One R] (i j : n) : Matrix n n R :=
  Matrix.single i j 1

/-- A square matrix of size `m` is regular nilpotent: nilpotent with a single Jordan block, that is
`A ^ m = 0` and `A ^ (m - 1) ≠ 0`. -/
def IsRegularNilpotent {m : ℕ} {R : Type*} [Semiring R] (A : Matrix (Fin m) (Fin m) R) : Prop :=
  A ^ m = 0 ∧ A ^ (m - 1) ≠ 0

/-- `T` is the parallel sum of two nilpotent matrices whose sum is invertible. -/
def IsNilpotentResidue {m : ℕ} {F : Type*} [Field F] (T : Matrix (Fin m) (Fin m) F) : Prop :=
  ∃ N C : Matrix (Fin m) (Fin m) F, IsNilpotent N ∧ IsNilpotent C ∧ IsUnit (N + C) ∧
    T = parallelSum N C

end Golovanov2026ParallelSum


