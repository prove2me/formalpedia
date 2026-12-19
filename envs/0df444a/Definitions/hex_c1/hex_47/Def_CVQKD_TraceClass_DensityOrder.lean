-- Prove2me | Definitions.hex_c1.hex_47.Def_CVQKD_TraceClass_DensityOrder
-- name    : CVQKD_TraceClass_DensityOrder
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:12:58.971165+00:00
-- url     : https://prove2.me/theorems/c1473e9e-c330-5681-b2b3-dd0eaef68d09
-- title:
--   CVQKD Gaussian definitions for TraceClass / DensityOrder
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.TraceClass.DensityOrder` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Operator order and finite sums for the actual positive density integral. Specifically, it provides `positiveMap_operator_mono` (1 declaration in total).
--
--   Mathematically, these definitions belong to the formalized continuous-variable quantum key distribution infrastructure layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.TraceClass.DensityOrder` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/TraceClass/DensityOrder.lean#L18-L23

import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Theorems.hex_ca.hex_38.Thm_CVQKD_TraceClass_HermitianTC_operator_le_iff_positive_sub

/-! Operator order and finite sums for the actual positive density integral. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open MeasureTheory TopologicalSpace
namespace CVQKD.TraceClass.HermitianTC
open ContinuousLinearMap
variable {X H G J : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

theorem positiveMap_operator_mono (Φ : HermitianTC H →ₗ[ℝ] HermitianTC G)
    (hΦ : ∀ T, Positive T → Positive (Φ T)) {T S : HermitianTC H}
    (hTS : operator T ≤ operator S) : operator (Φ T) ≤ operator (Φ S) := by
  rw [operator_le_iff_positive_sub]
  rw [← map_sub]
  exact hΦ (S - T) ((operator_le_iff_positive_sub T S).mp hTS)

end CVQKD.TraceClass.HermitianTC


