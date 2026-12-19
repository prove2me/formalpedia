-- Prove2me | Definitions.hex_99.hex_f2.Def_CVQKD_Components_FiniteCopySpectra_GaussExt
-- name    : CVQKD_Components_FiniteCopySpectra_GaussExt
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:15:03.579545+00:00
-- url     : https://prove2.me/theorems/99f2f38e-8094-5ab9-b1f0-15af1c935bbb
-- title:
--   CVQKD Gaussian definitions for Components / FiniteCopySpectra (Gaussian extension)
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Components.FiniteCopySpectra` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. It extends the already-published shared definition bundle `Definitions.Def_CVQKD_Components_FiniteCopySpectra` with the additional declarations required specifically by the Gaussian-modulation proof. Both literal actual finite-copy spectral resolutions. The actual coefficient bridges precede the positive trace-norm column-series transport. Specifically, it provides `bobConditional_positive_spectralResolution`, `eveMarginal_positive_spectralResolution`, `oneCopyEveColumn_norm_hasSum`, `unconditionalEveColumn_norm_hasSum` (4 declarations in total).
--
--   Mathematically, these definitions belong to the optical kernel, conditional/unconditional spectrum, and Gaussian coordinate decompositions layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Components.FiniteCopySpectra` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Components/FiniteCopySpectra.lean#L21-L160

import Definitions.hex_36.hex_79.Def_CVQKD_Components_ActualABNormalForm
import Definitions.hex_d1.hex_36.Def_CVQKD_Components_BobLaw
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_ae.hex_33.Def_CVQKD_Components_FiniteColumnProducts
import Definitions.hex_50.hex_b2.Def_CVQKD_Components_FiniteCopyBobNormalization
import Definitions.hex_da.hex_6f.Def_CVQKD_Components_FiniteCopyCoherent
import Definitions.hex_23.hex_58.Def_CVQKD_Components_FiniteCopyCoordinates
import Definitions.hex_0c.hex_45.Def_CVQKD_Components_FiniteCopySpectra
import Definitions.hex_e5.hex_18.Def_CVQKD_Components_MarginalFields
import Definitions.hex_b5.hex_cf.Def_CVQKD_Components_MarginalFields_GaussExt
import Definitions.hex_df.hex_d7.Def_CVQKD_Components_OneCopyConditional
import Definitions.hex_62.hex_1c.Def_CVQKD_Components_OneCopyConditionalKernel
import Definitions.hex_1a.hex_30.Def_CVQKD_Components_OneCopyConditionalSpectrum
import Definitions.hex_c0.hex_48.Def_CVQKD_Components_OneCopyUnconditionalSpectrum
import Definitions.hex_b2.hex_4c.Def_CVQKD_Components_OneModeThermal
import Definitions.hex_f6.hex_bb.Def_CVQKD_Components_Parameters
import Definitions.hex_49.hex_bb.Def_CVQKD_Components_RetainedDensity
import Definitions.hex_3c.hex_17.Def_CVQKD_Components_RetainedDensity_GaussExt
import Definitions.hex_a1.hex_c9.Def_CVQKD_Components_SqueezingParameters
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_02.hex_c8.Def_CVQKD_Purification_PureMarginals
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_c9.hex_82.Def_CVQKD_TraceClass_PositiveColumnSpectrum
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_62.hex_b9.Thm_CVQKD_Components_finiteConditionalColumn_gram
import Theorems.hex_94.hex_ea.Thm_CVQKD_Components_finiteConditionalColumn_hasSum
import Theorems.hex_29.hex_c0.Thm_CVQKD_Components_finiteUnconditionalColumn_gram
import Theorems.hex_2a.hex_59.Thm_CVQKD_Components_finiteUnconditionalColumn_hasSum
import Theorems.hex_d6.hex_29.Thm_CVQKD_Components_oneCopyEveColumn_norm_sq
import Theorems.hex_ae.hex_a8.Thm_CVQKD_Components_twoModeThermalWeight_hasSum
import Theorems.hex_f7.hex_cd.Thm_CVQKD_Components_unconditionalEveColumn_norm_sq

/-! Both literal actual finite-copy spectral resolutions. The actual
coefficient bridges precede the positive trace-norm column-series transport. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

theorem unconditionalEveColumn_norm_hasSum (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    HasSum (fun k => ‖unconditionalEveColumn Λ k‖ ^ 2) 1 := by
  simp only [unconditionalEveColumn_norm_sq Λ hΛ]
  exact twoModeThermalWeight_hasSum (unconditionalFirstRatio_nonneg Λ hΛ)
    (unconditionalFirstRatio_lt_one Λ hΛ) (unconditionalSecondRatio_nonneg Λ hΛ)
    (unconditionalSecondRatio_lt_one Λ hΛ)

theorem oneCopyEveColumn_norm_hasSum (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome 1) :
    HasSum (fun k => ‖oneCopyEveColumn Λ y k‖ ^ 2) 1 := by
  simp only [oneCopyEveColumn_norm_sq Λ hΛ]
  exact thermalWeight_hasSum (conditionalRatio_nonneg Λ hΛ) (conditionalRatio_lt_one Λ hΛ)

/-- Literal reviewed unconditional endpoint for every positive copy count. -/
theorem eveMarginal_positive_spectralResolution :
    ∀ (n : ℕ), 0 < n → ∀ (Λ : ParameterMatrix), (1 - Λ * Λ.conjTranspose).PosDef →
    let a := 2 * aliceVariance Λ - 1
    let b := 2 * bobVariance Λ - 1
    let c := recordedCorrelation Λ
    let Δ := Real.sqrt ((a + b) ^ 2 - 16 * Complex.normSq c)
    let ν₁ := (Δ + a - b) / 2
    let ν₂ := (Δ - a + b) / 2
    let r₁ := (ν₁ - 1) / (ν₁ + 1)
    let r₂ := (ν₂ - 1) / (ν₂ + 1)
    let p := fun k : Fin n → ℕ × ℕ =>
      ∏ i : Fin n, ((1 - r₁) * (1 - r₂) * r₁ ^ (k i).1 * r₂ ^ (k i).2)
    0 ≤ r₁ ∧ r₁ < 1 ∧ 0 ≤ r₂ ∧ r₂ < 1 ∧
    ∃ e : {k : Fin n → ℕ × ℕ // 0 < p k} → CanonicalCopy n,
      Orthonormal ℂ e ∧
      (∀ k, operator (eveMarginal n Λ) (e k) = (p k.val : ℂ) • e k) ∧
      HasSum (fun k => p k.val • rankOneHermitian (e k)) (eveMarginal n Λ) ∧
      (Submodule.span ℂ (Set.range e)).topologicalClosure =
        (LinearMap.ker (operator (eveMarginal n Λ)).toLinearMap)ᗮ := by
  intro n hn Λ hΛ
  dsimp only
  have hD := spectralDiscriminant_normSq Λ
  unfold quantumA quantumB at hD
  rw [hD]
  refine ⟨unconditionalFirstRatio_nonneg Λ hΛ, unconditionalFirstRatio_lt_one Λ hΛ,
    unconditionalSecondRatio_nonneg Λ hΛ, unconditionalSecondRatio_lt_one Λ hΛ, ?_⟩
  exact positive_spectralResolution_of_columnGram (finiteUnconditionalWeight n Λ)
    (finiteUnconditionalColumn n Λ) (eveMarginal n Λ) (finiteUnconditionalWeight_nonneg n Λ hΛ)
    (fun j k => by by_cases hjk : j = k <;> simpa only [hjk, if_true, if_false] using
      finiteUnconditionalColumn_gram n Λ hΛ j k)
    (finiteUnconditionalColumn_hasSum n hn Λ hΛ)

/-- Literal reviewed Bob-conditional endpoint for every actual record. -/
theorem bobConditional_positive_spectralResolution :
    ∀ (n : ℕ), 0 < n → ∀ (Λ : ParameterMatrix), (1 - Λ * Λ.conjTranspose).PosDef →
    ∀ y : Outcome n,
    let vc := aliceVariance Λ - Complex.normSq (recordedCorrelation Λ) / bobVariance Λ
    let rc := 1 - 1 / vc
    let p := fun k : Fin n → ℕ => ∏ i : Fin n, ((1 - rc) * rc ^ (k i))
    0 ≤ rc ∧ rc < 1 ∧
    ∃ e : {k : Fin n → ℕ // 0 < p k} → CanonicalCopy n,
      Orthonormal ℂ e ∧
      (∀ k, operator (bobConditional n Λ y) (e k) = (p k.val : ℂ) • e k) ∧
      HasSum (fun k => p k.val • rankOneHermitian (e k)) (bobConditional n Λ y) ∧
      (Submodule.span ℂ (Set.range e)).topologicalClosure =
        (LinearMap.ker (operator (bobConditional n Λ y)).toLinearMap)ᗮ := by
  intro n hn Λ hΛ y
  dsimp only
  rw [Complex.normSq_eq_norm_sq]
  refine ⟨conditionalRatio_nonneg Λ hΛ, conditionalRatio_lt_one Λ hΛ, ?_⟩
  exact positive_spectralResolution_of_columnGram (finiteConditionalWeight n Λ)
    (finiteConditionalColumn n Λ y) (bobConditional n Λ y) (finiteConditionalWeight_nonneg n Λ hΛ)
    (fun j k => by by_cases hjk : j = k <;> simpa only [hjk, if_true, if_false] using
      finiteConditionalColumn_gram n Λ hΛ y j k)
    (finiteConditionalColumn_hasSum n hn Λ hΛ y)

end CVQKD.Components


