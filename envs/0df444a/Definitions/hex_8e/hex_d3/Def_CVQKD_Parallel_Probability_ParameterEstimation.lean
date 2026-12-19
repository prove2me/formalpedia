-- Prove2me | Definitions.hex_8e.hex_d3.Def_CVQKD_Parallel_Probability_ParameterEstimation
-- name    : CVQKD_Parallel_Probability_ParameterEstimation
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:15:50.609413+00:00
-- url     : https://prove2.me/theorems/8ed35d51-8d19-52ba-bba9-dff1eb1a1ec7
-- title:
--   CVQKD Gaussian definitions for Parallel / Probability / ParameterEstimation
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Parallel.Probability.ParameterEstimation` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. False acceptance for the original Gaussian comparison components. The six MGFs are derived from their actual trace density. The union bound does not assume independence between statistics, and acceptance is never normalized. Specifically, it provides `integrable_actualSix_exp`, `integrable_exp_standardizedSix`, `mgf_actualSix`, `mgf_standardizedSix`, `standardizedSixEnergy` (5 declarations in total).
--
--   Mathematically, these definitions belong to the parallel clipping assembly, confidence bounds, reconciliation, and leftover hashing layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Parallel.Probability.ParameterEstimation` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Parallel/Probability/ParameterEstimation.lean#L17-L65

import Definitions.hex_bb.hex_89.Def_CVQKD_Components_ClassicalDefinitions
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_a8.hex_f5.Def_CVQKD_Parallel_Probability_Confidence
import Definitions.hex_c6.hex_70.Def_CVQKD_Parallel_Probability_ConfidenceCore
import Definitions.hex_5a.hex_23.Def_CVQKD_Parallel_Probability_ConfidenceTopology
import Definitions.hex_de.hex_72.Def_CVQKD_Parallel_Probability_GammaTails
import Definitions.hex_d0.hex_ec.Def_CVQKD_Parallel_Probability_GaussianSixForms
import Definitions.hex_b1.hex_9d.Def_CVQKD_Parallel_Probability_RecordLaw
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! False acceptance for the original Gaussian comparison components. The six
MGFs are derived from their actual trace density. The union bound does not
assume independence between statistics, and acceptance is never normalized. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory ProbabilityTheory
namespace CVQKD.Parallel.Probability
open CVQKD.Components CVQKD.VirtualSymmetry CVQKD.Heterodyne CVQKD.Fock CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

/-- Exact integrability of every six-statistic exponential moment in the actual law. -/
theorem integrable_actualSix_exp (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (j : Fin 6) {t : ℝ}
    (ht : t * sixForm j (componentParameters Λ) < 1) :
    Integrable (fun z => Real.exp (t * ‖sixRecord n j z‖ ^ 2)) (actualRecordLaw n Λ) :=
  (integrable_actualRecordLaw_iff n hn Λ hΛ _).mpr (integrable_classicalSixMGF n Λ hΛ j ht)

/-- Exact MGF of each literal norm statistic; there is no independence premise. -/
theorem mgf_actualSix (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (j : Fin 6) {t : ℝ}
    (ht : t * sixForm j (componentParameters Λ) < 1) :
    mgf (fun z => ‖sixRecord n j z‖ ^ 2) (actualRecordLaw n Λ) t =
      ((1 - t * sixForm j (componentParameters Λ))⁻¹) ^ n := by
  rw [mgf, integral_actualRecordLaw n hn Λ hΛ]
  exact integral_classicalSixMGF n Λ hΛ j ht

/-- The literal squared norm divided by its actual one-copy variance. -/
def standardizedSixEnergy (n : ℕ) (Λ : ParameterMatrix) (j : Fin 6) (z : Records n) : ℝ :=
  ‖sixRecord n j z‖ ^ 2 / sixForm j (componentParameters Λ)

theorem integrable_exp_standardizedSix (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (j : Fin 6) (θ : ℝ) (hθ : θ < 1) :
    Integrable (fun z => Real.exp (θ * standardizedSixEnergy n Λ j z)) (actualRecordLaw n Λ) := by
  have hv := sixForm_component_pos Λ hΛ j
  have he : (θ / sixForm j (componentParameters Λ)) * sixForm j (componentParameters Λ) = θ :=
    div_mul_cancel₀ θ hv.ne'
  have hi := integrable_actualSix_exp n hn Λ hΛ j (t := θ / sixForm j (componentParameters Λ))
    (by rwa [he])
  convert hi using 1
  funext z
  congr 1
  unfold standardizedSixEnergy
  ring

theorem mgf_standardizedSix (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (j : Fin 6) (θ : ℝ) (hθ : θ < 1) :
    mgf (standardizedSixEnergy n Λ j) (actualRecordLaw n Λ) θ = ((1 - θ)⁻¹) ^ n := by
  have hv := sixForm_component_pos Λ hΛ j
  have he : (θ / sixForm j (componentParameters Λ)) * sixForm j (componentParameters Λ) = θ :=
    div_mul_cancel₀ θ hv.ne'
  have hm := mgf_actualSix n hn Λ hΛ j (t := θ / sixForm j (componentParameters Λ))
    (by rwa [he])
  rw [he] at hm
  unfold mgf at hm ⊢
  convert hm using 1
  congr 1
  funext z
  unfold standardizedSixEnergy
  ring

end CVQKD.Parallel.Probability


