-- Prove2me | Definitions.hex_8e.hex_25.Def_CVQKD_Parallel_Extraction_Whitening
-- name    : CVQKD_Parallel_Extraction_Whitening
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:02:35.505317+00:00
-- url     : https://prove2.me/theorems/8e25ae0e-d116-50fd-abcb-44dd87a4de7d
-- title:
--   CVQKD definitions for Parallel / Extraction / Whitening
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Parallel.Extraction.Whitening` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Finite singularity-safe whitening and the weighted Schatten estimate. There are no inverses in this construction. Specifically, it provides `fourthRoot`, `fourthRoot_four`, `fourthRoot_nonneg`, `fourthRoot_sq` (4 declarations in total).
--
--   Mathematically, these definitions belong to the parallel information reconciliation, verification tagging, and leftover-hashing privacy amplification layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Parallel.Extraction.Whitening` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Parallel/Extraction/Whitening.lean#L13-L24

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-! Finite singularity-safe whitening and the weighted Schatten estimate.
There are no inverses in this construction. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace
namespace CVQKD.Parallel.Extraction

variable {I : Type*} [Fintype I] [DecidableEq I]

def fourthRoot (S : Matrix I I ℂ) : Matrix I I ℂ := CFC.sqrt (CFC.sqrt S)

theorem fourthRoot_nonneg (S : Matrix I I ℂ) : 0 ≤ fourthRoot S := CFC.sqrt_nonneg _

theorem fourthRoot_sq (S : Matrix I I ℂ) :
    fourthRoot S * fourthRoot S = CFC.sqrt S :=
  CFC.sqrt_mul_sqrt_self _ (CFC.sqrt_nonneg S)

theorem fourthRoot_four {S : Matrix I I ℂ} (hS : 0 ≤ S) : fourthRoot S ^ 4 = S := by
  calc
    _ = (fourthRoot S * fourthRoot S) * (fourthRoot S * fourthRoot S) := by noncomm_ring
    _ = S := by rw [fourthRoot_sq, CFC.sqrt_mul_sqrt_self S hS]

end CVQKD.Parallel.Extraction


