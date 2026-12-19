-- Prove2me | Definitions.hex_d3.hex_51.Def_CVQKD_Parallel_Reconciliation_AlgebraGram_GaussExt
-- name    : CVQKD_Parallel_Reconciliation_AlgebraGram_GaussExt
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:15:17.854687+00:00
-- url     : https://prove2.me/theorems/d351f869-5f93-59df-b9cf-22270115fafc
-- title:
--   CVQKD Gaussian definitions for Parallel / Reconciliation / AlgebraGram (Gaussian extension)
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Parallel.Reconciliation.AlgebraGram` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. It extends the already-published shared definition bundle `Definitions.Def_CVQKD_Parallel_Reconciliation_AlgebraGram` with the additional declarations required specifically by the Gaussian-modulation proof. Specifically, it provides `R`, `R_transpose_mul`, `frame_mul_transpose` (3 declarations in total).
--
--   Mathematically, these definitions belong to the parallel clipping assembly, confidence bounds, reconciliation, and leftover hashing layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Parallel.Reconciliation.AlgebraGram` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Parallel/Reconciliation/AlgebraGram.lean#L22-L60

import Definitions.hex_6d.hex_50.Def_CVQKD_Parallel_Reconciliation_AlgebraGram
import Definitions.hex_9e.hex_e8.Def_CVQKD_Parallel_Reconciliation_AlgebraTable

noncomputable section

open scoped BigOperators Matrix
open Matrix WithLp

namespace CVQKD.Parallel.Reconciliation

/-- The literal weighted matrix `R_beta = sum_i beta_i A_i`. -/
def R (β : Block) : BlockMatrix := ∑ i, β i • A i

set_option maxHeartbeats 8000000 in
/-- Both matrix factors are the actual signed-table frame. -/
theorem frame_mul_transpose (v : Block) :
    frame v * (frame v)ᵀ = (‖v‖ ^ 2) • (1 : BlockMatrix) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [frame, act_apply, A, integerA, signedColumns, Matrix.mul_apply,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 8000000 in
/-- All weighted matrices have the exact norm identity from the manuscript. -/
theorem R_transpose_mul (β : Block) :
    (R β)ᵀ * R β = (‖β‖ ^ 2) • (1 : BlockMatrix) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [R, A, integerA, signedColumns, Matrix.mul_apply,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ] <;> ring

/- Actual axiom closure for each completed statement in this module. -/

end CVQKD.Parallel.Reconciliation


