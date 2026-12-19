-- Prove2me | Definitions.hex_40.hex_ef.Def_CVQKD_SecondSimplification_Reference
-- name    : CVQKD_SecondSimplification_Reference
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:23:19.920903+00:00
-- url     : https://prove2.me/theorems/40ef9f02-531e-5b43-b31a-771c8e958cc9
-- title:
--   CVQKD Gaussian definitions for SecondSimplification / Reference
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.SecondSimplification.Reference` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Direct domination by the original actual Eve marginal. The lower filter is only a bounded operator. No clipped-reference normalization occurs. Specifically, it provides `actual_filtered_marginal_domination`, `lowerClipFilter_sq_le`, `sandwich_original_reference_cap` (3 declarations in total).
--
--   Mathematically, these definitions belong to the pre-postprocessing operator inequality, averaged trace pairings, and Gaussian reference reductions layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.SecondSimplification.Reference` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/SecondSimplification/Reference.lean#L18-L80

import Definitions.hex_54.hex_9e.Def_CVQKD_Amplitude_Certificate
import Definitions.hex_d1.hex_36.Def_CVQKD_Components_BobLaw
import Definitions.hex_6f.hex_9e.Def_CVQKD_Components_BobLaw_GaussExt
import Definitions.hex_4a.hex_01.Def_CVQKD_Components_ClippingOperators
import Definitions.hex_e2.hex_b4.Def_CVQKD_Components_CovarianceAlgebra
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_e5.hex_18.Def_CVQKD_Components_MarginalFields
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_b2.hex_0c.Def_CVQKD_Fock_Separable
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_3e.hex_1a.Def_CVQKD_Parallel_ClippingAssembly_Acceptance
import Definitions.hex_08.hex_99.Def_CVQKD_Parallel_ClippingAssembly_ActualClipping
import Definitions.hex_66.hex_06.Def_CVQKD_Parallel_ClippingAssembly_ActualDensity
import Definitions.hex_77.hex_5d.Def_CVQKD_Parallel_ClippingAssembly_ClippingAlgebra
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_70.hex_64.Thm_CVQKD_TraceClass_HermitianTC_densityIntegral_operator_mono

/-! Direct domination by the original actual Eve marginal.  The lower filter
is only a bounded operator.  No clipped-reference normalization occurs. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter TopologicalSpace
open scoped ComplexOrder Classical CVQKD.Resolution
namespace CVQKD.SecondSimplification
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Components CVQKD.Amplitude CVQKD.VirtualSymmetry CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.Operator CVQKD.Integration CVQKD.Parallel.ClippingAssembly CVQKD.Parallel.Probability ContinuousLinearMap

section General
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Scalar CFC order on one state; no comparison of noncommuting minima. -/
theorem lowerClipFilter_sq_le {α : ℝ} (hα : 0 < α)
    {ρ : HermitianTC H} (hρ : Positive ρ) :
    lowerClipFilter α ρ ^ 2 ≤ (1 / α) • operator ρ := by
  have hs : IsSelfAdjoint (operator ρ) :=
    IsSelfAdjoint.of_nonneg ((nonneg_iff_isPositive _).mpr hρ)
  change cfc (fun x : ℝ => Real.sqrt (min 1 (x / α))) (operator ρ) ^ 2 ≤ _
  rw [← cfc_pow _ 2 (operator ρ) (clipping_f_continuous α).continuousOn hs,
    ← cfc_const_mul_id (1 / α) (operator ρ) hs]
  apply cfc_mono
  · intro x hx
    have hx0 := spectrum_nonneg_of_nonneg ((nonneg_iff_isPositive _).mpr hρ) hx
    rw [Real.sq_sqrt (le_min zero_le_one (div_nonneg hx0 hα.le))]
    simpa only [div_eq_mul_inv, one_mul, mul_one, mul_comm] using min_le_right (1 : ℝ) (x / α)
  · exact ((clipping_f_continuous α).pow 2).continuousOn
  · exact (continuous_const.mul continuous_id).continuousOn

/-- Direct bounded sandwich cap, with the original state on the right. -/
theorem sandwich_original_reference_cap (F : H →L[ℂ] H) (hF : 0 ≤ F)
    {T ρ : HermitianTC H} {α β : ℝ} (hβ : 0 ≤ β)
    (hFρ : F ^ 2 ≤ (1 / α) • operator ρ)
    (hT : operator T ≤ β • (1 : H →L[ℂ] H)) :
    operator (sandwichMap F T) ≤ (β / α) • operator ρ := by
  have hs : F.adjoint = F := ((nonneg_iff_isPositive _).mp hF).isSymmetric.clm_adjoint_eq
  have h := star_right_conjugate_le_conjugate hT F
  change F * operator T * F.adjoint ≤ F * (β • 1) * F.adjoint at h
  rw [hs, mul_smul_comm, mul_one, smul_mul_assoc, ← pow_two] at h
  have h' := h.trans (smul_le_smul_of_nonneg_left hFρ hβ)
  simpa only [sandwichMap_operator, sandwich, ← mul_def, hs, smul_smul,
    div_eq_mul_inv, mul_one, one_mul, mul_assoc] using h'

end General

/-- The literal two-record accepted filtered amplitude has a Bob marginal
dominated by the original unconditional Eve state, at coefficient beta/alpha. -/
theorem actual_filtered_marginal_domination (n : ℕ) (hn : 0 < n)
    {A : Set (Records n)} (hA : MeasurableSet A) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (y : Outcome n) :
    operator (densityIntegral (fun x => continuousClippingWitness n A Λ α β (x,y)) volume) ≤
      ((β / α) * gaussianDensity n (bobVariance Λ) y) • operator (eveMarginal n Λ) := by
  let F := lowerClipFilter α (eveMarginal n Λ)
  let G := fun y => upperClipFilter β (bobConditional n Λ y)
  have hF := clipping_F_contraction α (operator (eveMarginal n Λ))
  have hfull : operator (densityIntegral (fun x => fullWitness n Λ F G (x,y)) volume) ≤
      ((β / α) * gaussianDensity n (bobVariance Λ) y) • operator (eveMarginal n Λ) := by
    rw [fullWitness_bobIntegral n hn Λ hΛ F G y, map_smul]
    have hGb : operator (sandwichMap (G y) (bobConditional n Λ y)) ≤
        β • (1 : CanonicalCopy n →L[ℂ] CanonicalCopy n) :=
      (clipping_G_caps hβ (bobConditional_positive n hn Λ hΛ y)).2
    have hcap := sandwich_original_reference_cap F hF.1 hβ.le
      (lowerClipFilter_sq_le hα (eveMarginal_positive n hn Λ hΛ))
      hGb
    have hp := gaussianDensity_nonneg n
      (lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)) y
    simpa only [smul_smul, mul_comm] using
      smul_le_smul_of_nonneg_left hcap hp
  apply le_trans _ hfull
  exact densityIntegral_operator_mono (acceptedWitness_fiber_integrable n hn hA Λ hΛ F G y)
    (fullWitness_fiber_integrable n hn Λ hΛ F G y)
    (Eventually.of_forall (fun x => indicator_positive (fullWitness_positive n Λ F G) A (x,y)))
    (Eventually.of_forall (fun x => fullWitness_positive n Λ F G (x,y)))
    (Eventually.of_forall (fun x => indicator_operator_le (fullWitness_positive n Λ F G) A (x,y)))

end CVQKD.SecondSimplification


