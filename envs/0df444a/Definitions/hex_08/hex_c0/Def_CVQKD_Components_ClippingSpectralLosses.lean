-- Prove2me | Definitions.hex_08.hex_c0.Def_CVQKD_Components_ClippingSpectralLosses
-- name    : CVQKD_Components_ClippingSpectralLosses
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:56.067682+00:00
-- url     : https://prove2.me/theorems/08c0e64b-f761-5fec-908a-1b7dd2c3ae49
-- title:
--   CVQKD Gaussian definitions for Components / ClippingSpectralLosses
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Components.ClippingSpectralLosses` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Map the positive spectral trace-norm series to actual CFC loss traces, then restore every zero-weight occupation index. Specifically, it provides `ClippingLossPair`, `clippingLossPair_of_positive_spectralResolution`, `lowerClippingLoss_hasSum`, `upperClippingLoss_hasSum` (4 declarations in total).
--
--   Mathematically, these definitions belong to the optical kernel, conditional/unconditional spectrum, and Gaussian coordinate decompositions layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Components.ClippingSpectralLosses` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Components/ClippingSpectralLosses.lean#L12-L81

import Definitions.hex_47.hex_8c.Def_CVQKD_Components_ClippingFunctions
import Definitions.hex_4a.hex_01.Def_CVQKD_Components_ClippingOperators
import Definitions.hex_46.hex_ec.Def_CVQKD_TraceClass_ContinuousSpectralTrace
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap

/-! Map the positive spectral trace-norm series to actual CFC loss traces,
then restore every zero-weight occupation index. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
namespace CVQKD.Components
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
variable {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem lowerClippingLoss_hasSum (ρ : HermitianTC H) (hρ : Positive ρ)
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (e : {i : I // 0 < p i} → H) (hon : Orthonormal ℂ e)
    (he : ∀ i, operator ρ (e i) = (p i.val : ℂ) • e i)
    (hs : HasSum (fun i => p i.val • rankOneHermitian (e i)) ρ)
    {α : ℝ} (hα : 0 < α) :
    HasSum (fun i => p i * (1 - min 1 (p i / α)))
      (realTrace (clippingLoss (lowerClipScalar α) ρ)) := by
  have ht := spectral_sandwich_trace_hasSum ρ hρ (fun i : {i : I // 0 < p i} => p i.val)
    e hon he hs (clipDefectScalar (lowerClipScalar α))
    (continuous_clipDefectScalar (continuous_lowerClipScalar α))
  simp only [lowerClipScalar_weighted_loss hα (hp _)] at ht
  apply (hasSum_subtype_iff_of_support_subset (s := {i : I | 0 < p i})
    (f := fun i => p i * (1 - min 1 (p i / α))) ?_).mp ht
  intro i hi
  by_contra hn
  have hz : p i = 0 := le_antisymm (le_of_not_gt hn) (hp i)
  exact hi (by simp [hz])

theorem upperClippingLoss_hasSum (ρ : HermitianTC H) (hρ : Positive ρ)
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (e : {i : I // 0 < p i} → H) (hon : Orthonormal ℂ e)
    (he : ∀ i, operator ρ (e i) = (p i.val : ℂ) • e i)
    (hs : HasSum (fun i => p i.val • rankOneHermitian (e i)) ρ)
    {β : ℝ} (hβ : 0 < β) :
    HasSum (fun i => max (p i - β) 0)
      (realTrace (clippingLoss (upperClipScalar β) ρ)) := by
  have ht := spectral_sandwich_trace_hasSum ρ hρ (fun i : {i : I // 0 < p i} => p i.val)
    e hon he hs (clipDefectScalar (upperClipScalar β))
    (continuous_clipDefectScalar (continuous_upperClipScalar hβ))
  simp only [upperClipScalar_weighted_loss hβ] at ht
  apply (hasSum_subtype_iff_of_support_subset (s := {i : I | 0 < p i})
    (f := fun i => max (p i - β) 0) ?_).mp ht
  intro i hi
  by_contra hn
  have hz : p i = 0 := le_antisymm (le_of_not_gt hn) (hp i)
  exact hi (by simp [hz, max_eq_right (neg_nonpos.mpr hβ.le)])

def ClippingLossPair (ρ : HermitianTC H) (p : I → ℝ) : Prop :=
  ∀ (α : ℝ), 0 < α → ∀ (β : ℝ), 0 < β →
    let f := fun x : ℝ => Real.sqrt (min 1 (x / α))
    let g := fun x : ℝ => Real.sqrt (β / max β x)
    let F := cfc f (operator ρ)
    let G := cfc g (operator ρ)
    let LF := sandwichMap (cfc (fun x => Real.sqrt (1 - (f x) ^ 2)) (operator ρ)) ρ
    let LG := sandwichMap (cfc (fun x => Real.sqrt (1 - (g x) ^ 2)) (operator ρ)) ρ
    Positive LF ∧ Positive LG ∧
    operator LF = (1 - F ^ 2) * operator ρ ∧
    operator LG = (1 - G ^ 2) * operator ρ ∧
    HasSum (fun j => p j * (1 - min 1 (p j / α))) (realTrace LF) ∧
    HasSum (fun j => max (p j - β) 0) (realTrace LG) ∧
    realTrace LF = ∑' j, p j * (1 - min 1 (p j / α)) ∧
    realTrace LG = ∑' j, max (p j - β) 0 ∧
    (1 ≤ β → G = 1 ∧ LG = 0)

theorem clippingLossPair_of_positive_spectralResolution [Nontrivial H]
    (ρ : HermitianTC H) (hρ : Positive ρ) (htrace : realTrace ρ = 1)
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (e : {i : I // 0 < p i} → H) (hon : Orthonormal ℂ e)
    (he : ∀ i, operator ρ (e i) = (p i.val : ℂ) • e i)
    (hs : HasSum (fun i => p i.val • rankOneHermitian (e i)) ρ) :
    ClippingLossPair ρ p := by
  intro α hα β hβ
  have hF := lowerClippingLoss_hasSum ρ hρ p hp e hon he hs hα
  have hG := upperClippingLoss_hasSum ρ hρ p hp e hon he hs hβ
  refine ⟨clippingLoss_positive _ hρ, clippingLoss_positive _ hρ,
    lowerClippingLoss_operator hα hρ, upperClippingLoss_operator hβ hρ,
    hF, hG, hF.tsum_eq.symm, hG.tsum_eq.symm, ?_⟩
  intro hb
  exact ⟨upperClipFilter_eq_one hβ hb hρ htrace, upperClippingLoss_eq_zero hβ hb hρ htrace⟩

end CVQKD.Components


