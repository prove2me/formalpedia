-- Prove2me | Definitions.hex_21.hex_d8.Def_CVQKD_V035_GaussianInterface
-- name    : CVQKD_V035_GaussianInterface
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:28:49.428256+00:00
-- url     : https://prove2.me/theorems/21d85059-be2a-58d1-9024-13ab4438c13b
-- title:
--   CVQKD Gaussian definitions for V035 / GaussianInterface
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.V035.GaussianInterface` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Integration of the independently supplied Gaussian proofs with the existing normalized protocol. The certificate uses the same selected amplitude, original Eve marginal, Gaussian width and acceptance event as the optical reduction. Its analytic fields are constructed; none is a caller-supplied certificate. Specifically, it provides `normalizedAmplitudeCertificates`, `normalized_component_holevo_cap` (2 declarations in total).
--
--   Mathematically, these definitions belong to the integrated finite-key Gaussian-modulated CVQKD security theorems (v0.35/v0.36 namespace) layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.V035.GaussianInterface` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/V035/GaussianInterface.lean#L21-L60

import Definitions.hex_54.hex_9e.Def_CVQKD_Amplitude_Certificate
import Definitions.hex_a0.hex_37.Def_CVQKD_Amplitude_OpticalFields
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_7d.hex_0e.Def_CVQKD_HolevoScore_Certificate
import Definitions.hex_80.hex_3b.Def_CVQKD_HolevoScore_Geometry
import Definitions.hex_1f.hex_8b.Def_CVQKD_HolevoScore_Kernel_Adapter
import Definitions.hex_a4.hex_1b.Def_CVQKD_HolevoScore_Kernel_Base
import Definitions.hex_43.hex_e8.Def_CVQKD_HolevoScore_Majorant
import Definitions.hex_c7.hex_e9.Def_CVQKD_HolevoScore_MajorantGradient
import Definitions.hex_92.hex_dd.Def_CVQKD_HolevoScore_MajorantRounding
import Definitions.hex_43.hex_21.Def_CVQKD_HolevoScore_Matrix
import Definitions.hex_6b.hex_e6.Def_CVQKD_HolevoScore_Normalized
import Definitions.hex_8a.hex_5a.Def_CVQKD_HolevoScore_NormalizedRounding
import Definitions.hex_3a.hex_b7.Def_CVQKD_HolevoScore_Protocol
import Definitions.hex_9f.hex_ad.Def_CVQKD_Holevo_Pilot_Domain
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_a8.hex_f5.Def_CVQKD_Parallel_Probability_Confidence
import Definitions.hex_c6.hex_70.Def_CVQKD_Parallel_Probability_ConfidenceCore
import Definitions.hex_7f.hex_7f.Def_CVQKD_Parallel_Probability_ThermalEntropy
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_e4.hex_c2.Def_CVQKD_SecondSimplification_Thresholds
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_23.hex_70.Def_CVQKD_V035Parallel_Gaussian_ComponentError
import Definitions.hex_01.hex_97.Def_CVQKD_V035_Protocol
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Mathlib.Probability.Moments.MGFAnalytic

/-! Integration of the independently supplied Gaussian proofs with the existing
normalized protocol. The certificate uses the same selected amplitude, original
Eve marginal, Gaussian width and acceptance event as the optical reduction.
Its analytic fields are constructed; none is a caller-supplied certificate. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory
open scoped ComplexOrder Classical CVQKD.Resolution
namespace CVQKD.V035
open CVQKD.HolevoScore CVQKD.Parallel.Probability CVQKD.Parallel.Reconciliation CVQKD.Components CVQKD.VirtualSymmetry CVQKD.Fock CVQKD.Purification CVQKD.Amplitude CVQKD.SecondSimplification JointHolevoPilot

/-- The retained multiplier and weighted PSD rounding discharge the optical
component Holevo premise on the original complex covariance family. -/
theorem normalized_component_holevo_cap
    {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
    (P : Protocol n m r q V) (u chiBar : ℝ)
    (reference : Fin 4 → ℝ) (href : StrictPhysical reference)
    (kappaH c : ℝ) (hkappaH : 0 < kappaH)
    (hc : explicitIntercept reference ≤ c)
    (hround : ((P.data.score.scale kappaH).difference (explicitGradient reference)).psd)
    (hcap : c + kappaH * P.data.tau / kappaMinus n u ≤ chiBar)
    (Λ : ParameterMatrix) (_hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    (hg : componentParameters Λ ∈ P.data.score.region n u P.data.tau) :
    componentCovarianceHolevoBits Λ ≤ chiBar := by
  rw [← scalarHolevo_component]
  exact scaled_region_holevo_bound href P.data.score kappaH hkappaH
    c hc hround n u P.data.tau chiBar hcap hg

section Certificate
variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  (P : Protocol n m r q V) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
  (t u chiBar : ℝ) (ht : 0 < t) (hu : 0 < u) (hun : u < (n : ℝ) / 2)
  (reference : Fin 4 → ℝ) (href : StrictPhysical reference)
  (kappaH c : ℝ) (hkappaH : 0 < kappaH) (hc : explicitIntercept reference ≤ c)
  (hround : ((P.data.score.scale kappaH).difference (explicitGradient reference)).psd)
  (hcap : c + kappaH * P.data.tau / kappaMinus n u ≤ chiBar)

/-- The actual Gaussian certificate consumed by `arbitraryProjectedReduction_sharp`.
The independent pointwise component estimate supplies its averaged error field.
Joint measurability, integrability and marginal domination retain their proved
optical construction; the Holevo premise is discharged above. -/
def normalizedAmplitudeCertificates :
    AmplitudeCertificates n η P.data.toKernel.test.event
      (HolevoScore.componentError t u) (exponent n chiBar t) :=
  { (HolevoScore.actualCertificates P.data.score P.data.score_psd P.data.score_nonzero
      n P.data.toKernel.four_le_n η hη0 hη1 t u chiBar ht hu hun
      P.data.A P.data.B P.data.tau
      (normalized_component_holevo_cap P u chiBar reference href kappaH c hkappaH hc hround hcap)) with
    component_error := CVQKD.V035Parallel.Gaussian.selectedAmplitude_error_ae
      P.data.score P.data.score_psd P.data.score_nonzero n hη1
      t u P.data.A P.data.B P.data.tau ht hu hun }

end Certificate

end CVQKD.V035


