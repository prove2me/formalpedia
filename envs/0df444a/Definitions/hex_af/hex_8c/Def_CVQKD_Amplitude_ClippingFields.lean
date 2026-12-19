-- Prove2me | Definitions.hex_af.hex_8c.Def_CVQKD_Amplitude_ClippingFields
-- name    : CVQKD_Amplitude_ClippingFields
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:20:01.817615+00:00
-- url     : https://prove2.me/theorems/af8cf9af-e4c6-5df7-bda3-7d2700e2dd1a
-- title:
--   CVQKD Gaussian definitions for Amplitude / ClippingFields
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Amplitude.ClippingFields` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Actual aligned vector fields for the unchanged Gaussian filters and confidence region. Density identities are pointwise even at default parameters. Specifically, it provides `aestronglyMeasurable_apply`, `lowerAmplitudeFilter`, `memLp_apply_contraction`, `rankOne_indicator`, `rankOne_zero` (5 declarations in total).
--
--   Mathematically, these definitions belong to the Gaussian pointwise amplitude certificates and Gaussian-frame constructions layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Amplitude.ClippingFields` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Amplitude/ClippingFields.lean#L20-L51

import Definitions.hex_a0.hex_37.Def_CVQKD_Amplitude_OpticalFields
import Definitions.hex_4a.hex_01.Def_CVQKD_Components_ClippingOperators
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_6e.hex_44.Def_CVQKD_Integration_ThermalLosses
import Definitions.hex_85.hex_1b.Def_CVQKD_Integration_ThresholdFields
import Definitions.hex_8e.hex_d3.Def_CVQKD_Parallel_Probability_ParameterEstimation
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions

/-! Actual aligned vector fields for the unchanged Gaussian filters and
confidence region. Density identities are pointwise even at default parameters. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter TopologicalSpace
open scoped ComplexOrder Classical CVQKD.Resolution
namespace CVQKD.Amplitude
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Components CVQKD.VirtualSymmetry CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.Operator CVQKD.Integration CVQKD.Parallel.ClippingAssembly CVQKD.Parallel.Probability

section General
variable {X H G : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

theorem aestronglyMeasurable_apply {A : X → H →L[ℂ] G} {v : X → H}
    (hA : AEStronglyMeasurable A μ) (hv : AEStronglyMeasurable v μ) :
    AEStronglyMeasurable (fun x => A x (v x)) μ :=
  (show Continuous (fun p : (H →L[ℂ] G) × H => p.1 p.2) from
    continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable (hA.prodMk hv)

theorem memLp_apply_contraction {A : X → H →L[ℂ] G} {v : X → H}
    (hA : AEStronglyMeasurable A μ) (hv : MemLp v 2 μ)
    (hn : ∀ᵐ x ∂μ, ‖A x‖ ≤ 1) : MemLp (fun x => A x (v x)) 2 μ := by
  apply hv.of_le (aestronglyMeasurable_apply hA hv.1)
  filter_upwards [hn] with x hx
  exact ((A x).le_opNorm (v x)).trans
    ((mul_le_mul_of_nonneg_right hx (norm_nonneg (v x))).trans_eq (one_mul _))

variable [CompleteSpace H]

@[simp] theorem rankOne_zero : rankOneHermitian (0 : H) = 0 := by
  apply norm_eq_zero.mp
  simp only [rankOneHermitian_norm, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]

omit [MeasurableSpace X] in
theorem rankOne_indicator (A : Set X) (v : X → H) (x : X) :
    rankOneHermitian (A.indicator v x) = A.indicator (fun x => rankOneHermitian (v x)) x := by
  by_cases hx : x ∈ A
  · simp only [Set.indicator_of_mem hx]
  · simp only [Set.indicator_of_notMem hx, rankOne_zero]

end General

def lowerAmplitudeFilter (n : ℕ) (t : ℝ) (Λ : ParameterMatrix) :
    CanonicalCopy n →L[ℂ] CanonicalCopy n :=
  lowerClipFilter (actualLowerThreshold n Λ t) (eveMarginal n Λ)

end CVQKD.Amplitude


