-- Prove2me | Definitions.hex_75.hex_18.Def_CVQKD_Integration_ClippingLossBridge
-- name    : CVQKD_Integration_ClippingLossBridge
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:17:11.236899+00:00
-- url     : https://prove2.me/theorems/7518e3de-c57e-5cf1-9bb8-832b601de674
-- title:
--   CVQKD Gaussian definitions for Integration / ClippingLossBridge
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Integration.ClippingLossBridge` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Exact integration of the actual spectral loss and continuous assembly loss definitions. No new spectral or trace-cyclicity hypothesis is used. Specifically, it provides `filterLoss_eq_spectral_clippingLoss`, `lower_filterLoss_eq`, `lower_filterLoss_le_tail`, `lower_weight_loss_le_tail`, `spectral_clipping_decomposition`, `upper_filterLoss_eq`, `upper_filterLoss_le_tail`, `upper_weight_loss_le_tail` (8 declarations in total).
--
--   Mathematically, these definitions belong to the full-record optical/classical witness integration and measurability bridges layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Integration.ClippingLossBridge` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Integration/ClippingLossBridge.lean#L15-L87

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_75.hex_89.Def_CVQKD_Components_ActualClippingLosses
import Definitions.hex_47.hex_8c.Def_CVQKD_Components_ClippingFunctions
import Definitions.hex_4a.hex_01.Def_CVQKD_Components_ClippingOperators
import Definitions.hex_08.hex_c0.Def_CVQKD_Components_ClippingSpectralLosses
import Definitions.hex_77.hex_5d.Def_CVQKD_Parallel_ClippingAssembly_ClippingAlgebra
import Definitions.hex_ea.hex_b6.Def_CVQKD_Parallel_ClippingAssembly_Loss
import Definitions.hex_08.hex_d5.Def_CVQKD_Parallel_Probability_ThermalClippingWeights
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap

/-! Exact integration of the actual spectral loss and continuous assembly
loss definitions. No new spectral or trace-cyclicity hypothesis is used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
namespace CVQKD.Integration
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC ContinuousLinearMap
open CVQKD.Components CVQKD.Parallel.ClippingAssembly CVQKD.Parallel.Probability
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For a spectral filter, the original state is exactly its filtered part
plus the positive defect sandwich. -/
theorem spectral_clipping_decomposition (f : ℝ → ℝ) (hf : Continuous f)
    {ρ : HermitianTC H} (hρ : Positive ρ)
    (hb : ∀ x ∈ spectrum ℝ (operator ρ), (f x) ^ 2 ≤ 1) :
    ρ - sandwichMap (cfc f (operator ρ)) ρ = clippingLoss f ρ := by
  apply operator_injective
  rw [map_sub, clippingLoss_operator f hf hρ hb]
  have hc : Commute (cfc f (operator ρ)) (operator ρ) :=
    (Commute.refl (operator ρ)).cfc_real _
  have hs : IsSelfAdjoint (cfc f (operator ρ)) := IsSelfAdjoint.cfc
  change operator ρ - cfc f (operator ρ) * (operator ρ * star (cfc f (operator ρ))) = _
  rw [hs.star_eq, hc.eq.symm, ← mul_assoc, ← pow_two, sub_mul, one_mul]

/-- W5's lost trace equals W1's actual CFC defect trace. -/
theorem filterLoss_eq_spectral_clippingLoss (f : ℝ → ℝ) (hf : Continuous f)
    {ρ : HermitianTC H} (hρ : Positive ρ)
    (hb : ∀ x ∈ spectrum ℝ (operator ρ), (f x) ^ 2 ≤ 1) :
    filterLoss (cfc f (operator ρ)) ρ = realTrace (clippingLoss f ρ) := by
  rw [← spectral_clipping_decomposition f hf hρ hb, map_sub]
  rfl

theorem lower_filterLoss_eq {α : ℝ} (hα : 0 < α)
    {ρ : HermitianTC H} (hρ : Positive ρ) :
    filterLoss (lowerClipFilter α ρ) ρ = realTrace (clippingLoss (lowerClipScalar α) ρ) :=
  filterLoss_eq_spectral_clippingLoss _ (continuous_lowerClipScalar α) hρ
    (fun _ hx => lowerClipScalar_sq_le_one hα (positive_spectrum_nonneg hρ hx))

theorem upper_filterLoss_eq {β : ℝ} (hβ : 0 < β)
    {ρ : HermitianTC H} (hρ : Positive ρ) :
    filterLoss (upperClipFilter β ρ) ρ = realTrace (clippingLoss (upperClipScalar β) ρ) :=
  filterLoss_eq_spectral_clippingLoss _ (continuous_upperClipScalar hβ) hρ
    (fun x _ => upperClipScalar_sq_le_one hβ x)

/-- Strict threshold equality contributes zero, including zero weights. -/
theorem lower_weight_loss_le_tail {α p : ℝ} (hα : 0 < α) (hp : 0 ≤ p) :
    p * (1 - min 1 (p / α)) ≤ if p < α then p else 0 := by
  split_ifs with h
  · exact mul_le_of_le_one_right hp (sub_le_self _ (le_min zero_le_one (div_nonneg hp hα.le)))
  · have hpa : α ≤ p := le_of_not_gt h
    rw [min_eq_left ((le_div_iff₀ hα).mpr (by simpa using hpa))]
    simp

theorem upper_weight_loss_le_tail {β p : ℝ} (hβ : 0 < β) (hp : 0 ≤ p) :
    max (p - β) 0 ≤ if β < p then p else 0 := by
  split_ifs with h
  · exact max_le (sub_le_self _ hβ.le) hp
  · simp [max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]

/-- Tail probabilities can be used only after summability has been proved. -/
theorem lower_filterLoss_le_tail {ρ : HermitianTC H} (hρ : Positive ρ)
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hpair : ClippingLossPair ρ p)
    {α : ℝ} (hα : 0 < α)
    (hs : Summable (fun i => if p i < α then p i else 0)) :
    filterLoss (lowerClipFilter α ρ) ρ ≤ ∑' i, if p i < α then p i else 0 := by
  have h := hpair α hα 1 zero_lt_one
  have he : realTrace (clippingLoss (lowerClipScalar α) ρ) =
      ∑' i, p i * (1 - min 1 (p i / α)) := h.2.2.2.2.2.2.1
  rw [lower_filterLoss_eq hα hρ, he]
  exact Summable.tsum_le_tsum (fun i => lower_weight_loss_le_tail hα (hp i))
    h.2.2.2.2.1.summable hs

theorem upper_filterLoss_le_tail {ρ : HermitianTC H} (hρ : Positive ρ)
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hpair : ClippingLossPair ρ p)
    {β : ℝ} (hβ : 0 < β)
    (hs : Summable (fun i => if β < p i then p i else 0)) :
    filterLoss (upperClipFilter β ρ) ρ ≤ ∑' i, if β < p i then p i else 0 := by
  have h := hpair 1 zero_lt_one β hβ
  have he : realTrace (clippingLoss (upperClipScalar β) ρ) =
      ∑' i, max (p i - β) 0 := h.2.2.2.2.2.2.2.1
  rw [upper_filterLoss_eq hβ hρ, he]
  exact Summable.tsum_le_tsum (fun i => upper_weight_loss_le_tail hβ (hp i))
    h.2.2.2.2.2.1.summable hs

end CVQKD.Integration


