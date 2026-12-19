-- Prove2me | Definitions.hex_6d.hex_50.Def_CVQKD_Parallel_Reconciliation_AlgebraGram
-- name    : CVQKD_Parallel_Reconciliation_AlgebraGram
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:04:18.751063+00:00
-- url     : https://prove2.me/theorems/6d50f309-1118-5b41-a164-a52d944cf7cb
-- title:
--   CVQKD definitions for Parallel / Reconciliation / AlgebraGram
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Parallel.Reconciliation.AlgebraGram` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `act`, `act_apply`, `alpha`, `alpha_apply`, `alpha_eq_fixedTarget`, `fixedTargetMatrix`, `fixedTarget_transpose_mul`, `frame` (8 declarations in total).
--
--   Mathematically, these definitions belong to the parallel information reconciliation, verification tagging, and leftover-hashing privacy amplification layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Parallel.Reconciliation.AlgebraGram` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Parallel/Reconciliation/AlgebraGram.lean#L10-L69

import Definitions.hex_9e.hex_e8.Def_CVQKD_Parallel_Reconciliation_AlgebraTable

noncomputable section

open scoped BigOperators Matrix
open Matrix WithLp

namespace CVQKD.Parallel.Reconciliation

/-- Matrix action with the genuine Euclidean norm, not the function-space sup norm. -/
abbrev act (M : BlockMatrix) : Block →ₗ[ℝ] Block := Matrix.toLpLin 2 2 M

@[simp] theorem act_apply (M : BlockMatrix) (v : Block) (i : Fin 8) :
    act M v i = ∑ j, M i j * v j := rfl

/-- The matrix whose columns are `A_i v`. -/
def frame (v : Block) : BlockMatrix := fun row i => act (A i) v row

/-- The exact announced coefficients `alpha_i = u^T A_i v`. -/
def alpha (u v : Block) : Block := act (frame v)ᵀ u

/-- The fixed-target map has rows `u^T A_i`. -/
def fixedTargetMatrix (u : Block) : BlockMatrix :=
  fun i col => ∑ row, u row * A i row col

@[simp] theorem alpha_apply (u v : Block) (i : Fin 8) :
    alpha u v i = ∑ row, u row * act (A i) v row := by
  simp [alpha, frame, act_apply, mul_comm]

theorem alpha_eq_fixedTarget (u v : Block) :
    alpha u v = act (fixedTargetMatrix u) v := by
  ext i
  simp only [alpha_apply, act_apply, fixedTargetMatrix, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  ring

set_option maxHeartbeats 8000000 in
/-- Orthogonality of the fixed-target matrix, without a spherical-law assumption. -/
theorem fixedTarget_transpose_mul (u : Block) :
    (fixedTargetMatrix u)ᵀ * fixedTargetMatrix u = (‖u‖ ^ 2) • (1 : BlockMatrix) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fixedTargetMatrix, A, integerA, signedColumns, Matrix.mul_apply,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ] <;> ring

/- Actual axiom closure for each completed statement in this module. -/

end CVQKD.Parallel.Reconciliation


