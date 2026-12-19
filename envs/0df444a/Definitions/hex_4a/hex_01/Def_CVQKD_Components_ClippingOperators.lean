-- Prove2me | Definitions.hex_4a.hex_01.Def_CVQKD_Components_ClippingOperators
-- name    : CVQKD_Components_ClippingOperators
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:26.593613+00:00
-- url     : https://prove2.me/theorems/4a0193c9-c8db-54a4-a458-e6a5112034f1
-- title:
--   CVQKD Gaussian definitions for Components / ClippingOperators
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Components.ClippingOperators` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Actual bounded CFC filters and positive trace-class loss sandwiches. Products in the operator identities live only in the bounded-operator algebra. Specifically, it provides `clippingLoss`, `clippingLoss_operator`, `clippingLoss_positive`, `lowerClipFilter`, `lowerClippingLoss_operator`, `positive_spectrum_nonneg`, `upperClipFilter`, `upperClipFilter_eq_one`, `upperClippingLoss_eq_zero`, `upperClippingLoss_operator` (10 declarations in total).
--
--   Mathematically, these definitions belong to the optical kernel, conditional/unconditional spectrum, and Gaussian coordinate decompositions layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Components.ClippingOperators` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Components/ClippingOperators.lean#L14-L86

import Definitions.hex_47.hex_8c.Def_CVQKD_Components_ClippingFunctions
import Definitions.hex_46.hex_ec.Def_CVQKD_TraceClass_ContinuousSpectralTrace
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-! Actual bounded CFC filters and positive trace-class loss sandwiches.
Products in the operator identities live only in the bounded-operator algebra. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
namespace CVQKD.Components
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC ContinuousLinearMap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def lowerClipFilter (α : ℝ) (ρ : HermitianTC H) : H →L[ℂ] H :=
  cfc (lowerClipScalar α) (operator ρ)

def upperClipFilter (β : ℝ) (ρ : HermitianTC H) : H →L[ℂ] H :=
  cfc (upperClipScalar β) (operator ρ)

def clippingLoss (f : ℝ → ℝ) (ρ : HermitianTC H) : HermitianTC H :=
  sandwichMap (cfc (clipDefectScalar f) (operator ρ)) ρ

theorem clippingLoss_positive (f : ℝ → ℝ) {ρ : HermitianTC H} (hρ : Positive ρ) :
    Positive (clippingLoss f ρ) := sandwichMap_positive _ hρ

theorem clippingLoss_operator (f : ℝ → ℝ) (hf : Continuous f)
    {ρ : HermitianTC H} (hρ : Positive ρ)
    (hb : ∀ x ∈ spectrum ℝ (operator ρ), (f x) ^ 2 ≤ 1) :
    operator (clippingLoss f ρ) = (1 - (cfc f (operator ρ)) ^ 2) * operator ρ := by
  let A := cfc (clipDefectScalar f) (operator ρ)
  have hA : IsSelfAdjoint A := IsSelfAdjoint.cfc
  have hA2 : A ^ 2 = 1 - (cfc f (operator ρ)) ^ 2 := by
    calc
      A ^ 2 = cfc (fun x => (clipDefectScalar f x) ^ 2) (operator ρ) :=
        (cfc_pow _ 2 _ (continuous_clipDefectScalar hf).continuousOn hρ.isSelfAdjoint).symm
      _ = cfc (fun x => 1 - (f x) ^ 2) (operator ρ) :=
        cfc_congr (fun x hx => clipDefectScalar_sq (hb x hx))
      _ = 1 - (cfc f (operator ρ)) ^ 2 := by
        rw [cfc_sub (fun _ : ℝ => 1) (fun x : ℝ => (f x) ^ 2) (operator ρ)
          continuous_const.continuousOn (hf.pow 2).continuousOn,
          cfc_const_one (R := ℝ) (operator ρ) hρ.isSelfAdjoint,
          cfc_pow f 2 (operator ρ) hf.continuousOn hρ.isSelfAdjoint]
  have hc : Commute A (operator ρ) := (Commute.refl (operator ρ)).cfc_real _
  change A * (operator ρ * star A) = _
  rw [hA.star_eq, hc.eq.symm, ← mul_assoc, ← pow_two, hA2]

theorem positive_spectrum_nonneg {ρ : HermitianTC H} (hρ : Positive ρ)
    {x : ℝ} (hx : x ∈ spectrum ℝ (operator ρ)) : 0 ≤ x := by
  apply spectrum_nonneg_of_nonneg (a := operator ρ) _ hx
  exact (ContinuousLinearMap.nonneg_iff_isPositive (operator ρ)).mpr hρ

theorem lowerClippingLoss_operator {α : ℝ} (hα : 0 < α)
    {ρ : HermitianTC H} (hρ : Positive ρ) :
    operator (clippingLoss (lowerClipScalar α) ρ) =
      (1 - (lowerClipFilter α ρ) ^ 2) * operator ρ :=
  clippingLoss_operator _ (continuous_lowerClipScalar α) hρ
    (fun _ hx => lowerClipScalar_sq_le_one hα (positive_spectrum_nonneg hρ hx))

theorem upperClippingLoss_operator {β : ℝ} (hβ : 0 < β)
    {ρ : HermitianTC H} (hρ : Positive ρ) :
    operator (clippingLoss (upperClipScalar β) ρ) =
      (1 - (upperClipFilter β ρ) ^ 2) * operator ρ :=
  clippingLoss_operator _ (continuous_upperClipScalar hβ) hρ
    (fun x _ => upperClipScalar_sq_le_one hβ x)

theorem upperClipFilter_eq_one [Nontrivial H] {β : ℝ} (hβ : 0 < β) (hb : 1 ≤ β)
    {ρ : HermitianTC H} (hρ : Positive ρ) (ht : realTrace ρ = 1) :
    upperClipFilter β ρ = 1 := by
  unfold upperClipFilter
  rw [← cfc_const_one (R := ℝ) (operator ρ) hρ.isSelfAdjoint]
  apply cfc_congr
  intro x hx
  apply upperClipScalar_eq_one hβ
  calc
    x ≤ ‖x‖ := le_abs_self x
    _ ≤ ‖operator ρ‖ := spectrum.norm_le_norm_of_mem hx
    _ ≤ realTrace ρ := hρ.operator_norm_le
    _ = 1 := ht
    _ ≤ β := hb

theorem upperClippingLoss_eq_zero [Nontrivial H] {β : ℝ} (hβ : 0 < β) (hb : 1 ≤ β)
    {ρ : HermitianTC H} (hρ : Positive ρ) (ht : realTrace ρ = 1) :
    clippingLoss (upperClipScalar β) ρ = 0 := by
  apply operator_injective
  rw [upperClippingLoss_operator hβ hρ, upperClipFilter_eq_one hβ hb hρ ht]
  simp

end CVQKD.Components


