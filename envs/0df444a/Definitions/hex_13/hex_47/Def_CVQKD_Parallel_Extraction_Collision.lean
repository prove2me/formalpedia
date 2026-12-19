-- Prove2me | Definitions.hex_13.hex_47.Def_CVQKD_Parallel_Extraction_Collision
-- name    : CVQKD_Parallel_Extraction_Collision
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:02:31.874163+00:00
-- url     : https://prove2.me/theorems/13478eb1-9475-5190-990d-f0e5b3f43c90
-- title:
--   CVQKD definitions for Parallel / Extraction / Collision
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Parallel.Extraction.Collision` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Exact two-universal collision algebra in a real inner-product space. Its positive Gram-pair premise will be proved for the whitened PSD matrices. Specifically, it provides `hashCoefficient`, `hashDeviation` (2 declarations in total).
--
--   Mathematically, these definitions belong to the parallel information reconciliation, verification tagging, and leftover-hashing privacy amplification layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Parallel.Extraction.Collision` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Parallel/Extraction/Collision.lean#L12-L36

import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Mathlib.Algebra.Order.Chebyshev

/-! Exact two-universal collision algebra in a real inner-product space.
Its positive Gram-pair premise will be proved for the whitened PSD matrices. -/
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace CVQKD.Parallel.Extraction

variable {Z K F V : Type*} [Fintype Z] [Fintype K] [Fintype F] [DecidableEq K]

/-- The coefficient of an input block in the actual-minus-uniform output. -/
def hashCoefficient (h : Z → K) (z : Z) (k : K) : ℝ :=
  (if h z = k then 1 else 0) - (Fintype.card K : ℝ)⁻¹

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def hashDeviation (h : Z → K) (x : Z → V) (k : K) : V :=
  ∑ z, hashCoefficient h z k • x z

end CVQKD.Parallel.Extraction


