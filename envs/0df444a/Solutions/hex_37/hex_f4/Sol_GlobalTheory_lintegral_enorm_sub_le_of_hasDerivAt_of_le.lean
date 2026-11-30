-- Prove2me | solution 1 for GlobalTheory.lintegral_enorm_sub_le_of_hasDerivAt_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:42:08.114729+00:00
-- url     : https://prove2.me/submissions/f3b21d79-134c-4bef-83ef-73fb9ada262f

import Mathlib
import Definitions.hex_a2.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDerivAtIntegralDominatedFamily
import Theorems.hex_ae.hex_3e.Thm_GlobalTheory_enorm_sub_le_lintegral_of_hasDerivAt_complex
import Theorems.hex_68.hex_7a.Thm_GlobalTheory_exists_conull_stronglyMeasurable_uncurry
import Theorems.hex_a0.hex_34.Thm_GlobalTheory_stronglyMeasurable_uncurry_of_hasDerivAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory
open Set Filter Topology
namespace GlobalTheory
theorem _root_.solution {α : Type} [MeasurableSpace α] (μ : Measure α)
    (F F' : ℝ → α → ℂ) (h : ∀ x s, HasDerivAt (fun r => F r x) (F' s x) s)
    (hi : ∀ s, Integrable (F s) μ) {a b : ℝ} (hab : a ≤ b) (C : ENNReal)
    (hC : ∀ s ∈ Icc a b, ∫⁻ x, ‖F' s x‖ₑ ∂μ ≤ C) :
    ∫⁻ x, ‖F b x - F a x‖ₑ ∂μ ≤ C * ENNReal.ofReal (b - a) := by
  obtain ⟨N, hN, hNm⟩ := exists_conull_stronglyMeasurable_uncurry μ F
    (fun x => continuous_iff_continuousAt.2 fun s => (h x s).continuousAt)
    (fun s => (hi s).aestronglyMeasurable)
  have hd : ∀ x s, HasDerivAt (fun r => N.indicator (F r) x) (N.indicator (F' s) x) s := by
    intro x s
    by_cases hx : x ∈ N
    · simpa only [indicator_of_mem hx] using h x s
    · simpa only [indicator_of_notMem hx] using hasDerivAt_const s (0 : ℂ)
  have hm' := stronglyMeasurable_uncurry_of_hasDerivAt _ (fun s x => N.indicator (F' s) x) hd hNm
  obtain ⟨S, hS, hS0, hSf⟩ :=
    ((hi b).sub (hi a)).aefinStronglyMeasurable.exists_set_sigmaFinite
  have e1 : ∫⁻ x, ‖F b x - F a x‖ₑ ∂μ = ∫⁻ x in S, ‖F b x - F a x‖ₑ ∂μ := by
    rw [← lintegral_add_compl _ hS]
    have : ∫⁻ x in Sᶜ, ‖F b x - F a x‖ₑ ∂μ = 0 := by
      rw [← lintegral_zero]
      refine lintegral_congr_ae ?_
      filter_upwards [hS0] with x hx
      simp only [Pi.sub_apply, Pi.zero_apply] at hx
      simp [hx]
    rw [this, add_zero]
  rw [e1]
  calc ∫⁻ x in S, ‖F b x - F a x‖ₑ ∂μ
      ≤ ∫⁻ x in S, (∫⁻ r in Ioc a b, ‖N.indicator (F' r) x‖ₑ) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_of_ae hN] with x hx
        simpa only [indicator_of_mem hx] using
          enorm_sub_le_lintegral_of_hasDerivAt_complex _ _ (h x) hab
    _ = ∫⁻ r in Ioc a b, (∫⁻ x in S, ‖N.indicator (F' r) x‖ₑ ∂μ) := by
        symm
        exact lintegral_lintegral_swap (f := fun r x => ‖N.indicator (F' r) x‖ₑ)
          hm'.enorm.aemeasurable
    _ ≤ ∫⁻ _ in Ioc a b, C := by
        refine setLIntegral_mono' measurableSet_Ioc fun r hr => ?_
        refine le_trans ?_ (hC r (Ioc_subset_Icc_self hr))
        refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun x => ?_)
        by_cases hx : x ∈ N
        · simp [indicator_of_mem hx]
        · simp [indicator_of_notMem hx]
    _ = C * ENNReal.ofReal (b - a) := by simp
end GlobalTheory
