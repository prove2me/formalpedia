-- Prove2me | Definitions.hex_e0.hex_24.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry_GaussExt
-- name    : CVQKD_Parallel_Reconciliation_ReferenceGeometry_GaussExt
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:19:28.365485+00:00
-- url     : https://prove2.me/theorems/e024f309-95a9-50d9-832e-0cbeead476d5
-- title:
--   CVQKD Gaussian definitions for Parallel / Reconciliation / ReferenceGeometry (Gaussian extension)
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Parallel.Reconciliation.ReferenceGeometry` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. It extends the already-published shared definition bundle `Definitions.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry` with the additional declarations required specifically by the Gaussian-modulation proof. Exact grouping of interleaved real and imaginary record coordinates into consecutive real blocks of dimension eight. The grouping and blockwise maps are real Hilbert isometries, so their Lebesgue and Gaussian transport uses no spherical distribution or separate independent-block premise. Specifically, it provides `sum_block_norm_sq` (1 declaration in total).
--
--   Mathematically, these definitions belong to the parallel clipping assembly, confidence bounds, reconciliation, and leftover hashing layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Parallel.Reconciliation.ReferenceGeometry` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Parallel/Reconciliation/ReferenceGeometry.lean#L34-L37

import Definitions.hex_ac.hex_72.Def_CVQKD_Parallel_Reconciliation_Algebra
import Definitions.hex_9e.hex_e8.Def_CVQKD_Parallel_Reconciliation_AlgebraTable
import Definitions.hex_95.hex_a5.Def_CVQKD_Parallel_Reconciliation_Algebra_GaussExt
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! Exact grouping of interleaved real and imaginary record coordinates into
consecutive real blocks of dimension eight. The grouping and blockwise maps
are real Hilbert isometries, so their Lebesgue and Gaussian transport uses no
spherical distribution or separate independent-block premise. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
open MeasureTheory CVQKD.VirtualSymmetry
namespace CVQKD.Parallel.Reconciliation

/-- Exact conservation of squared norm under the actual block grouping. -/
theorem sum_block_norm_sq (n : ℕ) (hn : 4 ∣ n) (y : Outcome n) :
    ∑ b, ‖blockCoordinates n hn y b‖ ^ 2 = ‖y‖ ^ 2 := by
  rw [← PiLp.norm_sq_eq_of_L2, (blockCoordinates n hn).norm_map]

end CVQKD.Parallel.Reconciliation


