-- Prove2me | solution 1 for FoundationsRL.EluderUCB.reward_hoeffding_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:33:46.468911+00:00
-- url     : https://prove2.me/submissions/83e83512-5b40-4c37-b575-3062b5ca7811

import Mathlib
import Definitions.hex_ca.hex_f4.Def_FoundationsRL_EluderUCB_meanReward
import Definitions.hex_6d.hex_1f.Def_FoundationsRL_EluderUCB_IsStructuredBanditProcess

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace FoundationsRL.EluderUCB.HoeffAux

lemma hoeff_inner (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (b : ℝ) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (b * (y - ∫ z, z ∂ν) - b ^ 2 / 8)) ∂ν ≤ 1 := by
  have hb : ∀ᵐ y ∂ν, (id y : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_iff]; exact measure_mono_null (fun y hy => hy) hν
  have h := hasSubgaussianMGF_of_mem_Icc (μ := ν) (X := id) aemeasurable_id hb
  have hm := h.mgf_le b
  have hint := h.integrable_exp_mul b
  have heq : ∀ y, ENNReal.ofReal (Real.exp (b * (y - ∫ z, z ∂ν) - b ^ 2 / 8)) =
      ENNReal.ofReal (Real.exp (b * (id y - ν[id]))) * ENNReal.ofReal (Real.exp (-(b ^ 2 / 8))) := by
    intro y
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
  simp_rw [heq]
  rw [lintegral_mul_const _ (by fun_prop), ← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le)),
    ← ENNReal.ofReal_mul (integral_nonneg (fun _ => (Real.exp_pos _).le))]
  rw [ENNReal.ofReal_le_one]
  have hm' : ∫ y, Real.exp (b * (id y - ν[id])) ∂ν ≤ Real.exp (b ^ 2 / 8) := by
    have : mgf (fun y => id y - ν[id]) ν b = ∫ y, Real.exp (b * (id y - ν[id])) ∂ν := rfl
    rw [← this]
    refine hm.trans (le_of_eq ?_)
    congr 1
    norm_num
    ring
  calc (∫ y, Real.exp (b * (id y - ν[id])) ∂ν) * Real.exp (-(b ^ 2 / 8))
      ≤ Real.exp (b ^ 2 / 8) * Real.exp (-(b ^ 2 / 8)) :=
        mul_le_mul_of_nonneg_right hm' (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp

/-- Disintegration of `(X ω, r ω)` given the rectangle formula. -/
lemma disint {Ω W Act : Type*} [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSpace Act]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (M : Kernel Act ℝ) [IsMarkovKernel M] (X : Ω → W) (hX : Measurable X)
    (p : W → Act) (hp : Measurable p) (r : Ω → ℝ) (hr : Measurable r)
    (hrect : ∀ A B, MeasurableSet A → MeasurableSet B →
      P (X ⁻¹' A ∩ r ⁻¹' B) = ∫⁻ w in A, M (p w) B ∂(P.map X))
    (Φ : W × ℝ → ℝ≥0∞) (hΦ : Measurable Φ) :
    ∫⁻ ω, Φ (X ω, r ω) ∂P = ∫⁻ ω, ∫⁻ y, Φ (X ω, y) ∂(M (p (X ω))) ∂P := by
  have hf : Measurable (fun ω => (X ω, r ω)) := hX.prodMk hr
  have : IsProbabilityMeasure (P.map X) := Measure.isProbabilityMeasure_map hX.aemeasurable
  have hmap : P.map (fun ω => (X ω, r ω)) = (P.map X) ⊗ₘ (Kernel.comap M p hp) := by
    have : IsProbabilityMeasure (P.map (fun ω => (X ω, r ω))) :=
      Measure.isProbabilityMeasure_map hf.aemeasurable
    refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
    · rintro _ ⟨A, (hA : MeasurableSet A), B, (hB : MeasurableSet B), rfl⟩
      rw [Measure.compProd_apply_prod hA hB, Measure.map_apply hf (hA.prod hB)]
      have : (fun ω => (X ω, r ω)) ⁻¹' (A ×ˢ B) = X ⁻¹' A ∩ r ⁻¹' B := by ext; simp
      rw [this, hrect A B hA hB]
      rfl
    · simp [measure_univ]
  rw [← lintegral_map hΦ hf, hmap, Measure.lintegral_compProd hΦ]
  have hm : Measurable (fun w => ∫⁻ y, Φ (w, y) ∂(Kernel.comap M p hp w)) :=
    hΦ.lintegral_kernel_prod_right'
  rw [lintegral_map hm hX]
  rfl

lemma aux_main {Ω W Act : Type*} [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSpace Act]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (M : Kernel Act ℝ) [IsMarkovKernel M] (hM : ∀ p, M p (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hmeas : Measurable (meanReward M)) (X : Ω → W) (hX : Measurable X)
    (p : W → Act) (hp : Measurable p) (r : Ω → ℝ) (hr : Measurable r)
    (hrect : ∀ A B, MeasurableSet A → MeasurableSet B →
      P (X ⁻¹' A ∩ r ⁻¹' B) = ∫⁻ w in A, M (p w) B ∂(P.map X))
    (G : W → ℝ≥0∞) (hG : Measurable G) (b : W → ℝ) (hb : Measurable b) :
    ∫⁻ ω, G (X ω) * ENNReal.ofReal
        (Real.exp (b (X ω) * (r ω - meanReward M (p (X ω))) - b (X ω) ^ 2 / 8)) ∂P ≤
      ∫⁻ ω, G (X ω) ∂P := by
  have hmp : Measurable (fun w => meanReward M (p w)) := hmeas.comp hp
  have hΦ : Measurable (fun x : W × ℝ => G x.1 * ENNReal.ofReal
      (Real.exp (b x.1 * (x.2 - meanReward M (p x.1)) - b x.1 ^ 2 / 8))) := by
    have h1 : Measurable (fun x : W × ℝ => b x.1) := hb.comp measurable_fst
    have h2 : Measurable (fun x : W × ℝ => meanReward M (p x.1)) := hmp.comp measurable_fst
    exact (hG.comp measurable_fst).mul
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        ((h1.mul (measurable_snd.sub h2)).sub ((h1.pow_const 2).div_const 8))))
  rw [disint P M X hX p hp r hr hrect _ hΦ]
  refine lintegral_mono (fun ω => ?_)
  dsimp only
  rw [lintegral_const_mul _ (by fun_prop)]
  calc G (X ω) * ∫⁻ y, ENNReal.ofReal
        (Real.exp (b (X ω) * (y - meanReward M (p (X ω))) - b (X ω) ^ 2 / 8)) ∂(M (p (X ω)))
      ≤ G (X ω) * 1 := by
        gcongr
        exact hoeff_inner (M (p (X ω))) (hM _) (b (X ω))
    _ = G (X ω) := mul_one _

end FoundationsRL.EluderUCB.HoeffAux

open FoundationsRL.EluderUCB FoundationsRL.EluderUCB.HoeffAux in
theorem solution {Ω Act : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Act]
    (P : Measure Ω) [IsProbabilityMeasure P] (𝓗 : Filtration ℕ mΩ)
    (M : Kernel Act ℝ) [IsMarkovKernel M] (hM : ∀ p, M p (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hmeas : Measurable (meanReward M)) (T : ℕ)
    (π : ℕ → Ω → Act) (r : ℕ → Ω → ℝ) (hproc : IsStructuredBanditProcess P 𝓗 M T π r)
    (t : ℕ) (ht : t ∈ Finset.Icc 1 T)
    (G : Ω → ℝ≥0∞) (hG : Measurable[preRewardSigma 𝓗 π t] G)
    (b : Ω → ℝ) (hb : Measurable[preRewardSigma 𝓗 π t] b) :
    ∫⁻ ω, G ω * ENNReal.ofReal
        (Real.exp (b ω * (r t ω - meanReward M (π t ω)) - b ω ^ 2 / 8)) ∂P ≤
      ∫⁻ ω, G ω ∂P := by
  have hπ : Measurable[mΩ] (π t) := (hproc.measurable_decision t ht).mono (𝓗.le t) le_rfl
  have hr : Measurable[mΩ] (r t) := (hproc.measurable_reward t ht).mono (𝓗.le t) le_rfl
  have hle : preRewardSigma 𝓗 π t ≤ mΩ := sup_le (𝓗.le _) hπ.comap_le
  have hp0 : Measurable[preRewardSigma 𝓗 π t] (π t) :=
    (comap_measurable (π t)).mono le_sup_right le_rfl
  have hX : @Measurable Ω Ω mΩ (preRewardSigma 𝓗 π t) id := fun s hs => hle s hs
  have hrect : ∀ A B, MeasurableSet[preRewardSigma 𝓗 π t] A → MeasurableSet B →
      P (id ⁻¹' A ∩ r t ⁻¹' B) =
        ∫⁻ w in A, M (π t w) B ∂(@Measure.map Ω Ω mΩ (preRewardSigma 𝓗 π t) id P) := by
    intro A B hA hB
    have hlaw := hproc.reward_law t ht B hB
    have hint : Integrable ((r t ⁻¹' B).indicator (fun _ => (1 : ℝ))) P :=
      (integrable_const (1 : ℝ)).indicator (hr hB)
    have h1 := setIntegral_condExp hle hint hA
    rw [setIntegral_congr_ae (hle A hA) (hlaw.mono (fun ω h _ => h))] at h1
    have hMm : Measurable (fun ω => M (π t ω) B) := (Kernel.measurable_coe M hB).comp hπ
    rw [@setLIntegral_map Ω Ω mΩ (preRewardSigma 𝓗 π t) P (fun w => M (π t w) B) _ _ hA
      ((Kernel.measurable_coe M hB).comp hp0) hX]
    have h2 : ∫⁻ ω in A, M (π t ω) B ∂P =
        ENNReal.ofReal (∫ ω in A, (M (π t ω)).real B ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal]
      · refine lintegral_congr (fun ω => ?_)
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      · refine Integrable.of_bound (C := 1) (hMm.ennreal_toReal.aestronglyMeasurable) ?_
        exact Filter.Eventually.of_forall (fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
      · exact Filter.Eventually.of_forall (fun ω => measureReal_nonneg)
    simp only [Set.preimage_id_eq, id]
    rw [h2, h1, integral_indicator (hr hB), setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
      Measure.restrict_apply (hr hB), Set.inter_comm]
  exact @aux_main Ω Ω Act mΩ (preRewardSigma 𝓗 π t) _ P _ M _ hM hmeas id hX (π t) hp0 (r t) hr
    hrect G hG b hb
