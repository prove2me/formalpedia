-- Prove2me | Definitions.hex_ef.hex_9a.Def_CVQKD_Parallel_Reconciliation_AcceptanceBox
-- name    : CVQKD_Parallel_Reconciliation_AcceptanceBox
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:22.234658+00:00
-- url     : https://prove2.me/theorems/ef9ae88f-4316-59d3-916d-6b5ce330894b
-- title:
--   CVQKD Gaussian definitions for Parallel / Reconciliation / AcceptanceBox
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Parallel.Reconciliation.AcceptanceBox` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Actual inclusive rectangular acceptance, implemented by endpoint comparisons. The equivalence to whole-box inclusion is proved, rather than replacing the manuscript's test with a weaker point estimate. Specifically, it provides `continuous_empiricalGram` (1 declaration in total).
--
--   Mathematically, these definitions belong to the parallel clipping assembly, confidence bounds, reconciliation, and leftover hashing layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Parallel.Reconciliation.AcceptanceBox` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Parallel/Reconciliation/AcceptanceBox.lean#L98-L102

import Definitions.hex_4a.hex_2f.Def_CVQKD_Parallel_Reconciliation_Acceptance
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-! Actual inclusive rectangular acceptance, implemented by endpoint comparisons.
The equivalence to whole-box inclusion is proved, rather than replacing the
manuscript's test with a weaker point estimate. -/
noncomputable section
open MeasureTheory
open CVQKD.VirtualSymmetry
namespace CVQKD.Parallel.Reconciliation

theorem continuous_empiricalGram (n : ℕ) :
    Continuous (fun p : Outcome n × Outcome n => empiricalGram n p.1 p.2) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp only [empiricalGram] <;> fun_prop

end CVQKD.Parallel.Reconciliation


