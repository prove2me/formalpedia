-- Prove2me | Definitions.hex_d0.hex_ec.Def_CVQKD_Parallel_Probability_GaussianSixForms
-- name    : CVQKD_Parallel_Probability_GaussianSixForms
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:15:16.568767+00:00
-- url     : https://prove2.me/theorems/d0ecf6eb-4d77-59db-a041-1a2abe41a66c
-- title:
--   CVQKD Gaussian definitions for Parallel / Probability / GaussianSixForms
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Parallel.Probability.GaussianSixForms` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. The exact six actual norm MGFs and the empirical Gram coordinate identities. In particular the imaginary signs follow from `c = E[conj X * Y]`. Specifically, it provides `integrable_classicalSixMGF`, `integral_classicalSixMGF`, `sixForm_component_pos`, `sixRecord`, `integrable_classicalLinearMGF_explicit`, `sixForm_component_linear` (6 declarations in total).
--
--   Mathematically, these definitions belong to the parallel clipping assembly, confidence bounds, reconciliation, and leftover hashing layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Parallel.Probability.GaussianSixForms` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Parallel/Probability/GaussianSixForms.lean#L14-L118

import Definitions.hex_bb.hex_89.Def_CVQKD_Components_ClassicalDefinitions
import Definitions.hex_e2.hex_b4.Def_CVQKD_Components_CovarianceAlgebra
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_a8.hex_f5.Def_CVQKD_Parallel_Probability_Confidence
import Definitions.hex_c6.hex_70.Def_CVQKD_Parallel_Probability_ConfidenceCore
import Definitions.hex_8c.hex_b9.Def_CVQKD_Parallel_Probability_GaussianCopies
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! The exact six actual norm MGFs and the empirical Gram coordinate identities.
In particular the imaginary signs follow from `c = E[conj X * Y]`. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory
namespace CVQKD.Parallel.Probability
open CVQKD.Components CVQKD.VirtualSymmetry CVQKD.Heterodyne CVQKD.Fock CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

/-- The six literal vectors in manuscript order. -/
def sixRecord (n : ℕ) (j : Fin 6) (z : Records n) : Outcome n :=
  ![z.1, z.2, z.1 + z.2, z.1 - z.2,
    z.1 + Complex.I • z.2, z.1 - Complex.I • z.2] j

 theorem sixForm_component_linear (Λ : ParameterMatrix) :
    sixForm 0 (componentParameters Λ) = gaussianLinearVariance Λ 0 ∧
    sixForm 2 (componentParameters Λ) = gaussianLinearVariance Λ 1 ∧
    sixForm 3 (componentParameters Λ) = gaussianLinearVariance Λ (-1) ∧
    sixForm 4 (componentParameters Λ) = gaussianLinearVariance Λ Complex.I ∧
    sixForm 5 (componentParameters Λ) = gaussianLinearVariance Λ (-Complex.I) := by
  simp [sixForm, componentParameters, gaussianLinearVariance, Complex.mul_re, sub_eq_add_neg]

/-- Each of the six variance parameters is positive for an admissible component. -/
theorem sixForm_component_pos (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (j : Fin 6) :
    0 < sixForm j (componentParameters Λ) := by
  obtain ⟨h0, h2, h3, h4, h5⟩ := sixForm_component_linear Λ
  fin_cases j <;> dsimp [sixForm, componentParameters, sixRecord] at *
  · rw [h0]; exact gaussianLinearVariance_pos Λ hΛ 0
  · exact lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)
  · rw [h2]; exact gaussianLinearVariance_pos Λ hΛ 1
  · rw [h3]; exact gaussianLinearVariance_pos Λ hΛ (-1)
  · rw [h4]; exact gaussianLinearVariance_pos Λ hΛ Complex.I
  · rw [h5]; exact gaussianLinearVariance_pos Λ hΛ (-Complex.I)

/-- Exact six-statistic MGF integral for the actual classical density. -/
theorem integral_classicalSixMGF (n : ℕ) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (j : Fin 6) {t : ℝ}
    (ht : t * sixForm j (componentParameters Λ) < 1) :
    (∫ z : Records n, Real.exp (t * ‖sixRecord n j z‖ ^ 2) *
      classicalDensity n Λ z ∂recordMeasure n) =
      ((1 - t * sixForm j (componentParameters Λ))⁻¹) ^ n := by
  obtain ⟨h0, h2, h3, h4, h5⟩ := sixForm_component_linear Λ
  fin_cases j <;> dsimp [sixForm, componentParameters, sixRecord] at *
  · rw [h0] at ht ⊢
    simpa [classicalLinearMGF] using integral_classicalLinearMGF n Λ hΛ 0 ht
  · exact integral_classicalBobMGF n Λ hΛ ht
  · rw [h2] at ht ⊢
    simpa [classicalLinearMGF] using integral_classicalLinearMGF n Λ hΛ 1 ht
  · rw [h3] at ht ⊢
    simpa [classicalLinearMGF, sub_eq_add_neg] using
      integral_classicalLinearMGF n Λ hΛ (-1) ht
  · rw [h4] at ht ⊢
    simpa [classicalLinearMGF] using
      integral_classicalLinearMGF n Λ hΛ Complex.I ht
  · rw [h5] at ht ⊢
    simpa [classicalLinearMGF, sub_eq_add_neg] using
      integral_classicalLinearMGF n Λ hΛ (-Complex.I) ht

 theorem integrable_classicalLinearMGF_explicit (n : ℕ) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (b : ℂ) {t : ℝ}
    (ht : t * gaussianLinearVariance Λ b < 1) :
    Integrable (fun z : Records n => Real.exp (t * ‖z.1 + b • z.2‖ ^ 2) *
      classicalDensity n Λ z) (recordMeasure n) := by
  have h := integrable_classicalLinearMGF n Λ hΛ b ht
  unfold classicalLinearMGF at h
  exact h

theorem integrable_classicalSixMGF (n : ℕ) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (j : Fin 6) {t : ℝ}
    (ht : t * sixForm j (componentParameters Λ) < 1) :
    Integrable (fun z : Records n => Real.exp (t * ‖sixRecord n j z‖ ^ 2) *
      classicalDensity n Λ z) (recordMeasure n) := by
  obtain ⟨h0, h2, h3, h4, h5⟩ := sixForm_component_linear Λ
  fin_cases j <;> dsimp [sixForm, componentParameters, sixRecord] at *
  · rw [h0] at ht
    simpa using integrable_classicalLinearMGF_explicit n Λ hΛ 0 ht
  · exact integrable_classicalBobMGF n Λ hΛ ht
  · rw [h2] at ht
    simpa using integrable_classicalLinearMGF_explicit n Λ hΛ 1 ht
  · rw [h3] at ht
    simpa [sub_eq_add_neg] using
      integrable_classicalLinearMGF_explicit n Λ hΛ (-1) ht
  · rw [h4] at ht
    simpa using
      integrable_classicalLinearMGF_explicit n Λ hΛ Complex.I ht
  · rw [h5] at ht
    simpa [sub_eq_add_neg] using
      integrable_classicalLinearMGF_explicit n Λ hΛ (-Complex.I) ht

end CVQKD.Parallel.Probability


