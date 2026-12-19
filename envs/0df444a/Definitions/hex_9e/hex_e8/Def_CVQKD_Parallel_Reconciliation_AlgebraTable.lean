-- Prove2me | Definitions.hex_9e.hex_e8.Def_CVQKD_Parallel_Reconciliation_AlgebraTable
-- name    : CVQKD_Parallel_Reconciliation_AlgebraTable
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:02:09.321483+00:00
-- url     : https://prove2.me/theorems/9ee8d5bf-fb4a-5489-86fb-2a2131bb8574
-- title:
--   CVQKD definitions for Parallel / Reconciliation / AlgebraTable
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Parallel.Reconciliation.AlgebraTable` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. # Literal dimension-eight reconciliation algebra The signed columns below are exactly the table in the v0.5 manuscript, Section 8. No octonion convention is used to choose or change a sign. Finite integer identities are checked by ordinary kernel reduction. Polynomial identities over the reals are checked by `ring`, not numerical evaluation. Specifically, it provides `A`, `A_zero`, `Block`, `BlockMatrix`, `TargetBits`, `integerA`, `signedColumns` (7 declarations in total).
--
--   Mathematically, these definitions belong to the parallel information reconciliation, verification tagging, and leftover-hashing privacy amplification layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Parallel.Reconciliation.AlgebraTable` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Parallel/Reconciliation/AlgebraTable.lean#L21-L85

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Literal dimension-eight reconciliation algebra

The signed columns below are exactly the table in the v0.5 manuscript,
Section 8. No octonion convention is used to choose or change a sign.
Finite integer identities are checked by ordinary kernel reduction. Polynomial
identities over the reals are checked by `ring`, not numerical evaluation.
-/

noncomputable section

open scoped BigOperators Matrix
open Matrix WithLp

namespace CVQKD.Parallel.Reconciliation

abbrev Block := EuclideanSpace ℝ (Fin 8)
abbrev BlockMatrix := Matrix (Fin 8) (Fin 8) ℝ
abbrev TargetBits := Fin 8 → Bool

/-- Entry `-k` means that the specified column is minus standard basis vector `k`.
The displayed indices in the manuscript are one-based; Lean matrix indices are zero-based. -/
def signedColumns : Fin 8 → Fin 8 → ℤ :=
  ![![1, 2, 3, 4, 5, 6, 7, 8],
    ![2, -1, 4, -3, 6, -5, -8, 7],
    ![3, -4, -1, 2, 7, 8, -5, -6],
    ![4, 3, -2, -1, 8, -7, 6, -5],
    ![5, -6, -7, -8, -1, 2, 3, 4],
    ![6, 5, -8, 7, -2, -1, -4, 3],
    ![7, 8, 5, -6, -3, 4, -1, -2],
    ![8, -7, 6, 5, -4, -3, 2, -1]]

/-- Integer signed permutation matrices, before the faithful cast to the reals. -/
def integerA (i : Fin 8) : Matrix (Fin 8) (Fin 8) ℤ := fun row col =>
  if signedColumns i col = (row.val : ℤ) + 1 then 1
  else if signedColumns i col = -((row.val : ℤ) + 1) then -1 else 0

/-- The manuscript's literal real signed matrices. -/
def A (i : Fin 8) : BlockMatrix := (Int.castRingHom ℝ).mapMatrix (integerA i)

@[simp] theorem A_zero : A 0 = 1 := by
  have h : integerA 0 = 1 := by decide
  simp [A, h]

/- Actual axiom closure for each completed statement in this module. -/

end CVQKD.Parallel.Reconciliation


