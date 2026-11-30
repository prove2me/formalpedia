-- Prove2me | solution 1 for GlobalTheory.MomOne.TaylorRead.hat_laws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:54:55.340905+00:00
-- url     : https://prove2.me/submissions/f020249a-8220-4165-bb30-8d62352ab694

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Theorems.hex_5c.hex_c8.Thm_GlobalTheory_MomOne_TaylorRead_tay_add
import Theorems.hex_f7.hex_0c.Thm_GlobalTheory_MomOne_TaylorRead_tay_mul
import Theorems.hex_f0.hex_d2.Thm_GlobalTheory_MomOne_TaylorRead_tay_congr
import Theorems.hex_1b.hex_45.Thm_GlobalTheory_MomOne_TaylorRead_eventuallyEq_of_tay_eq
import Theorems.hex_bb.hex_7c.Thm_GlobalTheory_MomOne_TaylorRead_tay_const
import Theorems.hex_a7.hex_22.Thm_GlobalTheory_MomOne_TaylorRead_derivative_tay
import Theorems.hex_a4.hex_45.Thm_GlobalTheory_MomOne_TaylorRead_tay_id
import Theorems.hex_69.hex_b5.Thm_GlobalTheory_MomOne_TaylorRead_tay_comp_mul
import Theorems.hex_46.hex_ad.Thm_GlobalTheory_MomOne_TaylorRead_constantCoeff_subst_of
import Theorems.hex_04.hex_e8.Thm_GlobalTheory_MomOne_TaylorRead_subst_injective_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.TaylorRead
namespace GlobalTheory.MomOne.TaylorRead
theorem _root_.solution : ∀ (q : ℕ) [Fact q.Prime] (ι : ℂ ≃+* ℂ_[q]) (ℓ : ℂ_[q]⟦X⟧), constantCoeff ℓ = 0 → (∀ F G : ℂ → ℂ, AnalyticAt ℂ F 0 → AnalyticAt ℂ G 0 → hat ι ℓ (fun z => F z + G z) = hat ι ℓ F + hat ι ℓ G ∧ hat ι ℓ (fun z => F z * G z) = hat ι ℓ F * hat ι ℓ G ∧ ((∀ᶠ z in 𝓝[≠] (0 : ℂ), F z = G z) → hat ι ℓ F = hat ι ℓ G) ∧ (coeff 1 ℓ ≠ 0 → hat ι ℓ F = hat ι ℓ G → F =ᶠ[𝓝 0] G)) ∧ (∀ c : ℂ, hat ι ℓ (fun _ => c) = C (ι c)) ∧ hat ι ℓ (fun z => z) = ℓ ∧ (∀ F : ℂ → ℂ, constantCoeff (hat ι ℓ F) = ι (F 0)) ∧ (∀ F : ℂ → ℂ, AnalyticAt ℂ F 0 → derivative ℂ_[q] (hat ι ℓ F) = derivative ℂ_[q] ℓ * hat ι ℓ (deriv F)) ∧ (∀ (F : ℂ → ℂ) (α : ℂ), AnalyticAt ℂ F 0 → hat ι ℓ (fun z => F (α * z)) = hat ι (C (ι α) * ℓ) F) ∧ ∀ (F : ℂ → ℂ) (h : ℂ_[q]⟦X⟧), constantCoeff h = 0 → (hat ι ℓ F).subst h = hat ι (ℓ.subst h) F := by
  intro q _ ι ℓ hℓ
  have hs : HasSubst ℓ := HasSubst.of_constantCoeff_zero' hℓ
  refine ⟨fun F G hF hG => ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hat]
    rw [tay_add hF hG, map_add, subst_add hs]
  · simp only [hat]
    rw [tay_mul hF hG, map_mul, subst_mul hs]
  · intro h
    have : F =ᶠ[𝓝 0] G := (hF.frequently_eq_iff_eventually_eq hG).mp h.frequently
    simp only [hat]
    rw [tay_congr this]
  · intro h1 h
    apply eventuallyEq_of_tay_eq hF hG
    exact PowerSeries.map_injective (ι : ℂ →+* ℂ_[q]) ι.injective (subst_injective_of hℓ h1 h)
  · intro c
    simp only [hat]
    rw [tay_const, map_C, subst_C]
    rfl
  · simp only [hat]
    rw [tay_id, map_X, subst_X hs]
  · intro F
    simp only [hat]
    rw [constantCoeff_subst_of hℓ, ← coeff_zero_eq_constantCoeff_apply, coeff_map]
    simp [tay]
  · intro F _
    simp only [hat]
    rw [derivative_subst hs, mul_comm, ← derivative_tay]
    congr 2
    ext n
    simp [coeff_derivative]
  · intro F α _
    simp only [hat]
    have e : PowerSeries.map (ι : ℂ →+* ℂ_[q]) (rescale α (tay F))
        = rescale (ι α) (PowerSeries.map (ι : ℂ →+* ℂ_[q]) (tay F)) := by
      ext n
      simp [coeff_rescale]
    rw [tay_comp_mul, e, rescale_eq_subst, subst_comp_subst_apply (HasSubst.smul_X' _) hs,
      subst_smul hs, subst_X hs, smul_eq_C_mul]
  · intro F h hh
    simp only [hat]
    rw [subst_comp_subst_apply hs (HasSubst.of_constantCoeff_zero' hh)]
end GlobalTheory.MomOne.TaylorRead
