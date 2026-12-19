-- Prove2me | Definitions.hex_5a.hex_23.Def_CVQKD_Parallel_Probability_ConfidenceTopology
-- name    : CVQKD_Parallel_Probability_ConfidenceTopology
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:10.608956+00:00
-- url     : https://prove2.me/theorems/5a23d642-4af4-53d0-ad6b-b89154b94819
-- title:
--   CVQKD Gaussian definitions for Parallel / Probability / ConfidenceTopology
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Parallel.Probability.ConfidenceTopology` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Closedness, compactness, and measurable actual-component membership for the literal physical confidence region. No statistical premise is introduced. Specifically, it provides `measurable_componentParameters` (1 declaration in total).
--
--   Mathematically, these definitions belong to the parallel clipping assembly, confidence bounds, reconciliation, and leftover hashing layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Parallel.Probability.ConfidenceTopology` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Parallel/Probability/ConfidenceTopology.lean#L12-L28

import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_a8.hex_f5.Def_CVQKD_Parallel_Probability_Confidence
import Definitions.hex_18.hex_d2.Def_CVQKD_Resolution_AutomorphismCalculus
import Definitions.hex_df.hex_ac.Def_CVQKD_Resolution_BallAlgebra
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_85.hex_25.Def_CVQKD_Resolution_MatrixBallMass
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Theorems.hex_e0.hex_43.Thm_CVQKD_Resolution_measurable_matrix_inverse

/-! Closedness, compactness, and measurable actual-component membership for
the literal physical confidence region. No statistical premise is introduced. -/
noncomputable section
open scoped ComplexConjugate CVQKD.Resolution
open MeasureTheory Set
namespace CVQKD.Parallel.Probability
open CVQKD.Fock CVQKD.Components

/-- Actual parameter membership is measurable on the entire parameter space;
in particular this can be restricted to the unchanged original parameter law. -/
theorem measurable_componentParameters : Measurable componentParameters := by
  let : SecondCountableTopology ParameterMatrix :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
  have hl : Measurable leftCovariance := by
    exact CVQKD.Resolution.measurable_matrix_inverse.comp
      (show Continuous (fun Λ : ParameterMatrix => 1 - Λ * Λ.conjTranspose) by fun_prop).measurable
  have hr : Measurable rightCovariance := by
    exact CVQKD.Resolution.measurable_matrix_inverse.comp
      (show Continuous (fun Λ : ParameterMatrix => 1 - Λ.conjTranspose * Λ) by fun_prop).measurable
  have hc : Measurable crossCovariance := hl.mul measurable_id

  apply measurable_pi_lambda
  intro j
  fin_cases j <;> dsimp [componentParameters, aliceVariance, bobVariance, recordedCorrelation]
  all_goals fun_prop

end CVQKD.Parallel.Probability


