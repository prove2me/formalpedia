-- Prove2me | Definitions.hex_fc.hex_56.Def_CVQKD_VirtualSymmetry_GaussianReference
-- name    : CVQKD_VirtualSymmetry_GaussianReference
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:05.155835+00:00
-- url     : https://prove2.me/theorems/fc565eb2-9867-50d0-9448-d5e4a22e661d
-- title:
--   CVQKD Gaussian definitions for VirtualSymmetry / GaussianReference
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.VirtualSymmetry.GaussianReference` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Normalized Gaussian operator references transported from the fixed finite canonical input to arbitrary separable Eve. All target integrals are the ambient positive density integrals; completeness is used only at the finite source. The source operator span is finite, with no restriction on output rank. Specifically, it provides `FiniteReference`, `finiteGaussianReference`, `finiteGaussianReference_invariant`, `instCompleteSpaceFiniteReference` (4 declarations in total).
--
--   Mathematically, these definitions belong to the virtual Gaussian symmetrization and canonical physical-transport comparisons layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.VirtualSymmetry.GaussianReference` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/VirtualSymmetry/GaussianReference.lean#L19-L105

import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! Normalized Gaussian operator references transported from the fixed finite
canonical input to arbitrary separable Eve. All target integrals are the
ambient positive density integrals; completeness is used only at the finite
source. The source operator span is finite, with no restriction on output rank. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
open MeasureTheory MeasureTheory.Measure TopologicalSpace
namespace CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

variable {L I E : Type*} [MeasurableSpace L] {μ : Measure L} [IsProbabilityMeasure μ]
  [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]

abbrev FiniteReference := HermitianTC (EuclideanSpace ℂ I)

instance : CompleteSpace (FiniteReference (I := I)) := FiniteDimensional.complete ℝ _

def finiteGaussianReference (n : ℕ) (s : L → ℝ) (σ : L → FiniteReference (I := I))
    (μ : Measure L) (y : Outcome n) : FiniteReference (I := I) :=
  ∫ l, gaussianDensity n (s l) y • σ l ∂μ

omit [DecidableEq I] in
@[simp] theorem finiteGaussianReference_invariant (n : ℕ) (s : L → ℝ)
    (σ : L → FiniteReference (I := I)) (μ : Measure L)
    (U : CVQKD.Invariant.ModeUnitary n) (y : Outcome n) :
    finiteGaussianReference n s σ μ (outcomeAction n U y) = finiteGaussianReference n s σ μ y := by
  simp only [finiteGaussianReference, gaussianDensity_outcomeAction]

end CVQKD.VirtualSymmetry


