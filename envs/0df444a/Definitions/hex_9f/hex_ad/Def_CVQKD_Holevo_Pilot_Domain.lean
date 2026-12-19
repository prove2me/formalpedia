-- Prove2me | Definitions.hex_9f.hex_ad.Def_CVQKD_Holevo_Pilot_Domain
-- name    : CVQKD_Holevo_Pilot_Domain
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:17.443513+00:00
-- url     : https://prove2.me/theorems/9fad005f-b358-5a83-9f26-44f0d0ef81e6
-- title:
--   CVQKD Gaussian definitions for Holevo / Pilot / Domain
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Holevo.Pilot.Domain` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. An isolated outer relaxation of the UNCHANGED existential six-band region. No statistical theorem or production definition is replaced. Specifically, it provides `scalarA`, `scalarB`, `scalarConditional`, `scalarD`, `scalarHolevo`, `scalarHolevo_component`, `scalarHolevo_unsorted`, `scalarZ` (8 declarations in total).
--
--   Mathematically, these definitions belong to the formalized continuous-variable quantum key distribution infrastructure layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Holevo.Pilot.Domain` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Holevo/Pilot/Domain.lean#L109-L141

import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_f6.hex_bb.Def_CVQKD_Components_Parameters
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_a8.hex_f5.Def_CVQKD_Parallel_Probability_Confidence
import Definitions.hex_7f.hex_7f.Def_CVQKD_Parallel_Probability_ThermalEntropy

/-! An isolated outer relaxation of the UNCHANGED existential six-band region.
No statistical theorem or production definition is replaced. -/
noncomputable section
open scoped ComplexOrder
namespace JointHolevoPilot
open CVQKD.Parallel.Probability CVQKD.Components

def scalarA (g : Fin 4 → ℝ) : ℝ := 2 * g 0 - 1
def scalarB (g : Fin 4 → ℝ) : ℝ := 2 * g 1 - 1
def scalarZ (g : Fin 4 → ℝ) : ℝ := 4 * (g 2 ^ 2 + g 3 ^ 2)
def scalarD (g : Fin 4 → ℝ) : ℝ :=
  Real.sqrt ((scalarA g + scalarB g) ^ 2 - 4 * scalarZ g)
def scalarConditional (g : Fin 4 → ℝ) : ℝ :=
  scalarA g - scalarZ g / (scalarB g + 1)
def scalarHolevo (g : Fin 4 → ℝ) : ℝ :=
  covarianceHolevoBits ((scalarD g + |scalarA g - scalarB g|) / 2)
    ((scalarD g - |scalarA g - scalarB g|) / 2) (scalarConditional g)

/-- Exact agreement with the production covariance expression, even before
physicality is assumed. No correlation sign or symplectic ordering is changed. -/
theorem scalarHolevo_component (Λ : CVQKD.Fock.ParameterMatrix) :
    scalarHolevo (componentParameters Λ) = componentCovarianceHolevoBits Λ := by
  have hz : scalarZ (componentParameters Λ) = correlationAmplitude Λ ^ 2 := by
    change 4 * ((recordedCorrelation Λ).re ^ 2 + (recordedCorrelation Λ).im ^ 2) =
      (2 * ‖recordedCorrelation Λ‖) ^ 2
    rw [mul_pow, Complex.sq_norm]
    simp only [Complex.normSq_apply]
    ring
  have ha : scalarA (componentParameters Λ) = quantumA Λ := rfl
  have hb : scalarB (componentParameters Λ) = quantumB Λ := rfl
  unfold scalarHolevo scalarD scalarConditional
  rw [hz, ha, hb]
  rfl

/-- The two production symplectic orderings are explicitly interchangeable. -/
theorem scalarHolevo_unsorted (g : Fin 4 → ℝ) :
    scalarHolevo g = covarianceHolevoBits
      ((scalarD g + scalarA g - scalarB g) / 2)
      ((scalarD g - scalarA g + scalarB g) / 2) (scalarConditional g) :=
  (covarianceHolevoBits_sorted _ _ _ _).symm

end JointHolevoPilot


