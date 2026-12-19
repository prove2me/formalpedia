-- Prove2me | Definitions.hex_66.hex_06.Def_CVQKD_Parallel_ClippingAssembly_ActualDensity
-- name    : CVQKD_Parallel_ClippingAssembly_ActualDensity
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:15:13.762312+00:00
-- url     : https://prove2.me/theorems/6606e75c-adba-5804-9f66-a2a602197fef
-- title:
--   CVQKD Gaussian definitions for Parallel / ClippingAssembly / ActualDensity
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Parallel.ClippingAssembly.ActualDensity` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Sequential filtering on the literal, unrestricted Gaussian component fields. Both honest records remain arguments of every witness density. Specifically, it provides `firstLoss_integral`, `firstMarginal_integrable`, `firstWitness`, `firstWitness_bobIntegral`, `firstWitness_fiber_integrable`, `firstWitness_integrable`, `firstWitness_positive`, `fullWitness`, `fullWitness_bobIntegral`, `fullWitness_fiber_integrable`, and 7 further auxiliary declarations (17 declarations in total).
--
--   Mathematically, these definitions belong to the parallel clipping assembly, confidence bounds, reconciliation, and leftover hashing layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Parallel.ClippingAssembly.ActualDensity` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Parallel/ClippingAssembly/ActualDensity.lean#L14-L201

import Definitions.hex_d1.hex_36.Def_CVQKD_Components_BobLaw
import Definitions.hex_e2.hex_b4.Def_CVQKD_Components_CovarianceAlgebra
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_e5.hex_18.Def_CVQKD_Components_MarginalFields
import Definitions.hex_b5.hex_cf.Def_CVQKD_Components_MarginalFields_GaussExt
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_b2.hex_0c.Def_CVQKD_Fock_Separable
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_ea.hex_b6.Def_CVQKD_Parallel_ClippingAssembly_Loss
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_b7.hex_e1.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_70.hex_64.Thm_CVQKD_TraceClass_HermitianTC_densityIntegral_operator_mono
import Theorems.hex_1c.hex_d4.Thm_CVQKD_TraceClass_HermitianTC_sandwich_densityIntegral

/-! Sequential filtering on the literal, unrestricted Gaussian component
fields. Both honest records remain arguments of every witness density. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
open MeasureTheory MeasureTheory.Measure Filter
namespace CVQKD.Parallel.ClippingAssembly
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Components CVQKD.Operator CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry ContinuousLinearMap

/-- First filtering, retaining both honest records. -/
def firstWitness (n : ℕ) (Λ : ParameterMatrix)
    (G : Outcome n → CanonicalCopy n →L[ℂ] CanonicalCopy n) (z : Records n) :
    HermitianTC (CanonicalCopy n) :=
  sandwichMap (G z.2) (componentDensity n Set.univ Λ z)

/-- The full unaccepted sequential-filter witness. -/
def fullWitness (n : ℕ) (Λ : ParameterMatrix)
    (F : CanonicalCopy n →L[ℂ] CanonicalCopy n)
    (G : Outcome n → CanonicalCopy n →L[ℂ] CanonicalCopy n) (z : Records n) :
    HermitianTC (CanonicalCopy n) := sandwichMap F (firstWitness n Λ G z)

/-- The intermediate unconditional marginal, with the actual Gaussian
weight already contained in `bobDensity`. -/
def theta (n : ℕ) (Λ : ParameterMatrix)
    (G : Outcome n → CanonicalCopy n →L[ℂ] CanonicalCopy n) :
    HermitianTC (CanonicalCopy n) :=
  densityIntegral (fun y => sandwichMap (G y) (bobDensity n Λ y)) volume

theorem firstWitness_positive (n : ℕ) (Λ : ParameterMatrix)
    (G : Outcome n → CanonicalCopy n →L[ℂ] CanonicalCopy n) (z : Records n) :
    Positive (firstWitness n Λ G z) :=
  sandwichMap_positive _ (componentDensity_positive n Set.univ Λ z)

theorem fullWitness_positive (n : ℕ) (Λ : ParameterMatrix)
    (F : CanonicalCopy n →L[ℂ] CanonicalCopy n)
    (G : Outcome n → CanonicalCopy n →L[ℂ] CanonicalCopy n) (z : Records n) :
    Positive (fullWitness n Λ F G z) := sandwichMap_positive F (firstWitness_positive n Λ G z)

theorem firstWitness_integrable (n : ℕ) (Λ : ParameterMatrix)
    {G : Outcome n → CanonicalCopy n →L[ℂ] CanonicalCopy n}
    (hG : AEStronglyMeasurable G volume) (hGn : ∀ y, ‖G y‖ ≤ 1) :
    Integrable (firstWitness n Λ G) (recordMeasure n) :=
  sandwichField_integrable (hG.comp_quasiMeasurePreserving quasiMeasurePreserving_snd)
    (componentDensity_integrable_records n MeasurableSet.univ Λ)
    (Eventually.of_forall fun z => hGn z.2)

theorem fullWitness_integrable (n : ℕ) (Λ : ParameterMatrix)
    (F : CanonicalCopy n →L[ℂ] CanonicalCopy n)
    {G : Outcome n → CanonicalCopy n →L[ℂ] CanonicalCopy n}
    (hG : AEStronglyMeasurable G volume) (hGn : ∀ y, ‖G y‖ ≤ 1) :
    Integrable (fullWitness n Λ F G) (recordMeasure n) :=
  (sandwichCLM F).integrable_comp (firstWitness_integrable n Λ hG hGn)

theorem firstWitness_fiber_integrable (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    (G : Outcome n → CanonicalCopy n →L[ℂ] CanonicalCopy n) (y : Outcome n) :
    Integrable (fun x => firstWitness n Λ G (x,y)) volume :=
  (sandwichCLM (G y)).integrable_comp (componentDensity_bobFiber_integrable n hn Λ hΛ y)

theorem fullWitness_fiber_integrable (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    (F : CanonicalCopy n →L[ℂ] CanonicalCopy n)
    (G : Outcome n → CanonicalCopy n →L[ℂ] CanonicalCopy n) (y : Outcome n) :
    Integrable (fun x => fullWitness n Λ F G (x,y)) volume :=
  (sandwichCLM F).integrable_comp (firstWitness_fiber_integrable n hn Λ hΛ G y)

theorem firstWitness_bobIntegral (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    (G : Outcome n → CanonicalCopy n →L[ℂ] CanonicalCopy n) (y : Outcome n) :
    densityIntegral (fun x => firstWitness n Λ G (x,y)) volume =
      sandwichMap (G y) (bobDensity n Λ y) :=
  (sandwich_densityIntegral (G y) (componentDensity_bobFiber_integrable n hn Λ hΛ y)
    (Eventually.of_forall fun x => componentDensity_positive n Set.univ Λ (x,y))).symm

theorem fullWitness_bobIntegral (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    (F : CanonicalCopy n →L[ℂ] CanonicalCopy n)
    (G : Outcome n → CanonicalCopy n →L[ℂ] CanonicalCopy n) (y : Outcome n) :
    densityIntegral (fun x => fullWitness n Λ F G (x,y)) volume =
      gaussianDensity n (bobVariance Λ) y •
        sandwichMap F (sandwichMap (G y) (bobConditional n Λ y)) := by
  dsimp only [fullWitness]
  rw [← sandwich_densityIntegral F (firstWitness_fiber_integrable n hn Λ hΛ G y)
    (Eventually.of_forall fun x => firstWitness_positive n Λ G (x,y))]
  rw [firstWitness_bobIntegral n hn Λ hΛ G y,
    bobDensity_eq_density_smul_conditional n hn Λ hΛ y, map_smul, map_smul]

theorem firstMarginal_integrable (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    {G : Outcome n → CanonicalCopy n →L[ℂ] CanonicalCopy n}
    (hG : AEStronglyMeasurable G volume) (hGn : ∀ y, ‖G y‖ ≤ 1) :
    Integrable (fun y => sandwichMap (G y) (bobDensity n Λ y)) volume :=
  sandwichField_integrable hG (bobDensity_integrable n hn Λ hΛ) (Eventually.of_forall hGn)

theorem theta_positive (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    {G : Outcome n → CanonicalCopy n →L[ℂ] CanonicalCopy n}
    (hG : AEStronglyMeasurable G volume) (hGn : ∀ y, ‖G y‖ ≤ 1) :
    Positive (theta n Λ G) :=
  densityIntegral_positive (firstMarginal_integrable n hn Λ hΛ hG hGn)
    (Eventually.of_forall fun y => sandwichMap_positive _ (bobDensity_positive n hn Λ hΛ y))

/-- The needed order is on the averaged conditional filtering, not a
pointwise comparison between the full rank-one density and its witness. -/
theorem theta_le_marginal (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    {G : Outcome n → CanonicalCopy n →L[ℂ] CanonicalCopy n}
    (hG : AEStronglyMeasurable G volume) (hGn : ∀ y, ‖G y‖ ≤ 1)
    (hGc : ∀ y, operator (sandwichMap (G y) (bobConditional n Λ y)) ≤
      operator (bobConditional n Λ y)) :
    operator (theta n Λ G) ≤ operator (eveMarginal n Λ) := by
  apply densityIntegral_operator_mono (firstMarginal_integrable n hn Λ hΛ hG hGn)
    (bobDensity_integrable n hn Λ hΛ)
    (Eventually.of_forall fun y => sandwichMap_positive _ (bobDensity_positive n hn Λ hΛ y))
    (Eventually.of_forall (bobDensity_positive n hn Λ hΛ))
  apply Eventually.of_forall
  intro y
  rw [bobDensity_eq_density_smul_conditional n hn Λ hΛ y, map_smul, map_smul, map_smul]
  exact smul_le_smul_of_nonneg_left (hGc y)
    (gaussianDensity_nonneg n (lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)) y)

/-- The actual Gaussian-weighted conditional loss is integrable. This
never integrates the normalized conditional state against unweighted volume. -/
theorem weightedConditionalLoss_integrable (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    {G : Outcome n → CanonicalCopy n →L[ℂ] CanonicalCopy n}
    (hG : AEStronglyMeasurable G volume) (hGn : ∀ y, ‖G y‖ ≤ 1) :
    Integrable (fun y => gaussianDensity n (bobVariance Λ) y *
      filterLoss (G y) (bobConditional n Λ y)) volume := by
  have hi := filterLoss_integrable (componentDensity_integrable_records n MeasurableSet.univ Λ)
    (firstWitness_integrable n Λ hG hGn)
  apply hi.integral_prod_right.congr
  apply Eventually.of_forall
  intro y
  dsimp only
  rw [← filterLoss_densityIntegral (G y) (componentDensity_bobFiber_integrable n hn Λ hΛ y)
    (Eventually.of_forall fun x => componentDensity_positive n Set.univ Λ (x,y))]
  change filterLoss (G y) (bobDensity n Λ y) = _
  rw [bobDensity_eq_density_smul_conditional n hn Λ hΛ y, filterLoss_smul]

/-- The first integrated loss is the Gaussian-weighted conditional loss. -/
theorem firstLoss_integral (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    {G : Outcome n → CanonicalCopy n →L[ℂ] CanonicalCopy n}
    (hG : AEStronglyMeasurable G volume) (hGn : ∀ y, ‖G y‖ ≤ 1) :
    (∫ z, filterLoss (G z.2) (componentDensity n Set.univ Λ z) ∂recordMeasure n) =
      ∫ y, gaussianDensity n (bobVariance Λ) y * filterLoss (G y) (bobConditional n Λ y) := by
  have hi := filterLoss_integrable (componentDensity_integrable_records n MeasurableSet.univ Λ)
    (firstWitness_integrable n Λ hG hGn)
  rw [recordMeasure, integral_prod_symm _ hi]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  dsimp only
  rw [← filterLoss_densityIntegral (G y) (componentDensity_bobFiber_integrable n hn Λ hΛ y)
    (Eventually.of_forall fun x => componentDensity_positive n Set.univ Λ (x,y))]
  change filterLoss (G y) (bobDensity n Λ y) = _
  rw [bobDensity_eq_density_smul_conditional n hn Λ hΛ y, filterLoss_smul]

/-- The second integrated loss is the same fixed filter applied to Theta. -/
theorem secondLoss_integral (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    (F : CanonicalCopy n →L[ℂ] CanonicalCopy n)
    {G : Outcome n → CanonicalCopy n →L[ℂ] CanonicalCopy n}
    (hG : AEStronglyMeasurable G volume) (hGn : ∀ y, ‖G y‖ ≤ 1) :
    (∫ z, filterLoss F (firstWitness n Λ G z) ∂recordMeasure n) =
      filterLoss F (theta n Λ G) := by
  have hi := filterLoss_integrable (firstWitness_integrable n Λ hG hGn)
    (fullWitness_integrable n Λ F hG hGn)
  rw [recordMeasure, integral_prod_symm _ hi]
  rw [theta, filterLoss_densityIntegral F (firstMarginal_integrable n hn Λ hΛ hG hGn)
    (Eventually.of_forall fun y => sandwichMap_positive _ (bobDensity_positive n hn Λ hΛ y))]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  dsimp only
  rw [← filterLoss_densityIntegral F (firstWitness_fiber_integrable n hn Λ hΛ G y)
    (Eventually.of_forall fun x => firstWitness_positive n Λ G (x,y)),
    firstWitness_bobIntegral n hn Λ hΛ G y]

end CVQKD.Parallel.ClippingAssembly


