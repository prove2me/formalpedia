-- Prove2me | Definitions.hex_a8.hex_f5.Def_CVQKD_Parallel_Probability_Confidence
-- name    : CVQKD_Parallel_Probability_Confidence
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:44.598382+00:00
-- url     : https://prove2.me/theorems/a8f5baca-f098-59fd-9ce6-2bc2a5a5e124
-- title:
--   CVQKD Gaussian definitions for Parallel / Probability / Confidence
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Parallel.Probability.Confidence` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Literal scalar confidence construction for the actual recorded convention. This file does not assert Gaussian tail laws or a component certificate. Specifically, it provides `componentParameters`, `componentParameters_mem_physical`, `empiricalGram` (3 declarations in total).
--
--   Mathematically, these definitions belong to the parallel clipping assembly, confidence bounds, reconciliation, and leftover hashing layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Parallel.Probability.Confidence` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Parallel/Probability/Confidence.lean#L16-L51

import Definitions.hex_e2.hex_b4.Def_CVQKD_Components_CovarianceAlgebra
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_21.hex_80.Def_CVQKD_Components_ParameterBounds
import Definitions.hex_5f.hex_b8.Def_CVQKD_Components_ParameterBounds_GaussExt
import Definitions.hex_f6.hex_bb.Def_CVQKD_Components_Parameters
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_c6.hex_70.Def_CVQKD_Parallel_Probability_ConfidenceCore
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-! Literal scalar confidence construction for the actual recorded convention.
This file does not assert Gaussian tail laws or a component certificate. -/
noncomputable section
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory Set
namespace CVQKD.Parallel.Probability
open CVQKD.Fock CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.Components

/-- The four empirical Gram coordinates, in the manuscript's fixed order. -/
def empiricalGram (n : ℕ) (z : Records n) : Fin 4 → ℝ :=
  ![‖z.1‖ ^ 2 / (n : ℝ), ‖z.2‖ ^ 2 / (n : ℝ),
    (∑ i : Fin n, conj (z.1 i) * z.2 i).re / (n : ℝ),
    (∑ i : Fin n, conj (z.1 i) * z.2 i).im / (n : ℝ)]

/-- Actual covariance parameters; the correlation is E[conj X * Y]. -/
def componentParameters (Λ : ParameterMatrix) : Fin 4 → ℝ :=
  ![aliceVariance Λ, bobVariance Λ,
    (recordedCorrelation Λ).re, (recordedCorrelation Λ).im]

theorem componentParameters_mem_physical (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    componentParameters Λ ∈ physicalParameters := by
  refine ⟨aliceVariance_one_le Λ hΛ, bobVariance_one_le Λ hΛ, ?_⟩
  have h := correlationAmplitude_sq_le Λ hΛ
  simp only [correlationAmplitude, quantumA, quantumB, Complex.sq_norm,
    Complex.normSq_apply, mul_pow] at h
  change 4 * ((recordedCorrelation Λ).re ^ 2 + (recordedCorrelation Λ).im ^ 2) ≤
    (2 * aliceVariance Λ - 1) * (2 * bobVariance Λ - 1) - 1 -
      |2 * aliceVariance Λ - 2 * bobVariance Λ|
  convert h using 1 <;> ring_nf

end CVQKD.Parallel.Probability


