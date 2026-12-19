-- Prove2me | Definitions.hex_28.hex_fa.Def_CVQKD_SecondSimplification_TraceNormIntegration
-- name    : CVQKD_SecondSimplification_TraceNormIntegration
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:43.535839+00:00
-- url     : https://prove2.me/theorems/28fa2efe-2487-5eaf-89da-c50f676ca928
-- title:
--   CVQKD Gaussian definitions for SecondSimplification / TraceNormIntegration
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.SecondSimplification.TraceNormIntegration` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Ordinary Bochner integration in the completed, genuine Hermitian trace norm. The existing total positive integral is identified only on its proved integrable positive domain; its exceptional-input convention is unchanged. Specifically, it provides `densityIntegral_eq_bochner`, `densityIntegral_integrable_right`, `densityIntegral_measurable_right` (3 declarations in total).
--
--   Mathematically, these definitions belong to the pre-postprocessing operator inequality, averaged trace pairings, and Gaussian reference reductions layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.SecondSimplification.TraceNormIntegration` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/SecondSimplification/TraceNormIntegration.lean#L14-L41

import Definitions.hex_44.hex_29.Def_CVQKD_SecondSimplification_TraceNormCompleteness
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap

/-! Ordinary Bochner integration in the completed, genuine Hermitian trace
norm. The existing total positive integral is identified only on its proved
integrable positive domain; its exceptional-input convention is unchanged. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory MeasureTheory.Measure Filter TopologicalSpace
namespace CVQKD.SecondSimplification
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
variable {X H : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]

theorem densityIntegral_eq_bochner {f : X → HermitianTC H}
    (hf : Integrable f μ) (hp : ∀ᵐ x ∂μ, Positive (f x)) :
    densityIntegral f μ = ∫ x, f x ∂μ := by
  apply operator_injective
  rw [densityIntegral_operator hf hp]
  exact operatorCLM.integral_comp_comm hf

/-- Parameter measurability now follows directly from the Bochner integral,
without rebuilding positive square-root column approximations. -/
theorem densityIntegral_measurable_right
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]
    {f : X × Y → HermitianTC H}
    (hm : AEStronglyMeasurable f (μ.prod ν))
    (hi : ∀ᵐ x ∂μ, Integrable (fun y => f (x,y)) ν)
    (hp : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, Positive (f (x,y))) :
    AEStronglyMeasurable (fun x => densityIntegral (fun y => f (x,y)) ν) μ := by
  apply hm.integral_prod_right'.congr
  filter_upwards [hi, hp] with x hx hpx
  exact (densityIntegral_eq_bochner hx hpx).symm

theorem densityIntegral_integrable_right [SFinite μ]
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]
    {f : X × Y → HermitianTC H}
    (hf : Integrable f (μ.prod ν)) (hp : ∀ᵐ p ∂μ.prod ν, Positive (f p)) :
    Integrable (fun x => densityIntegral (fun y => f (x,y)) ν) μ := by
  apply hf.integral_prod_left.congr
  filter_upwards [hf.prod_right_ae, ae_ae_of_ae_prod hp] with x hx hpx
  exact (densityIntegral_eq_bochner hx hpx).symm

end CVQKD.SecondSimplification


