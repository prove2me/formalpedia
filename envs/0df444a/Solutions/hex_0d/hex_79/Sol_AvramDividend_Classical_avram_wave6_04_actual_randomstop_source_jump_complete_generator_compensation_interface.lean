-- Prove2me | solution 1 for AvramDividend.Classical.avram_wave6_04_actual_randomstop_source_jump_complete_generator_compensation_interface
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-01T23:56:40.369998+00:00
-- url     : https://prove2.me/submissions/b2a5917f-2dbd-4cb0-a8d8-32bbb8f7cb97

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_8a.hex_8a.Thm_AvramDividend_Classical_avram_wave6_04_actual_randomly_stopped_discounted_source_jump_expected_generator_drift
import Theorems.hex_7b.hex_97.Thm_AvramDividend_Classical_avram_wave6_04_original_rightcont_randomly_stopped_discount_weight_predictable
import Theorems.hex_0b.hex_d4.Thm_AvramDividend_Classical_avram_wave6_04_actual_predictable_contraction_source_product_L1_L2_energy
import Theorems.hex_85.hex_0c.Thm_AvramDividend_Classical_avram_wave6_04_actual_signed_predictable_generator_product_full_negative_L1_L2_energy
import Theorems.hex_99.hex_01.Thm_AvramDividend_Classical_avram_wave6_04_actual_signed_predictable_contraction_taylor_negative_mark_L1_tail
import Theorems.hex_ed.hex_cd.Thm_AvramDividend_Classical_avram_wave6_04_actual_signed_predictable_contraction_taylor_negative_mark_L2_tail
import Theorems.hex_cb.hex_af.Thm_AvramDividend_Classical_avram_wave6_04_actual_signed_predictable_generator_kernel_full_negative_mark_L1_tail
import Theorems.hex_43.hex_95.Thm_AvramDividend_Classical_avram_wave6_04_actual_signed_predictable_weight_generator_negative_mark_L1_tail

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Filter Set Topology AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (w : ℝ → ℝ) (C u v δ : ℝ)
    (hw : ContDiffOn ℝ 2 w (Ioo 0 C))
    (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y : ℝ, y < 0 → w y = 0)
    (hu : 0 < u) (hδ : 0 < δ) (hδone : δ ≤ 1)
    (huv : u + δ < v) (hv : v < C)
  :
    let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω =>
      ((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u, X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
    let K : Ω → @Measure ((ℝ≥0 × Ω) × ℝ)
        (@Prod.instMeasurableSpace _ _ (𝓕.rightCont.predictable)
          (inferInstance : MeasurableSpace ℝ)) := fun ω =>
      @Measure.map (ℝ≥0 × ℝ) ((ℝ≥0 × Ω) × ℝ)
        (inferInstance : MeasurableSpace (ℝ≥0 × ℝ))
        (@Prod.instMeasurableSpace _ _ (𝓕.rightCont.predictable)
          (inferInstance : MeasurableSpace ℝ))
        (fun p : ℝ≥0 × ℝ => ((p.1, ω), p.2)) (NX ω)
    ∀     (M : @Measure ((ℝ≥0 × Ω) × ℝ)
      (@Prod.instMeasurableSpace _ _ (𝓕.rightCont.predictable)
        (inferInstance : MeasurableSpace ℝ)))
    (hM : M = P.bind K)
    (T : ℝ≥0)
    (S : Set ((ℝ≥0 × Ω) × ℝ))
    (hST : S = {p | p.1.1 ≤ T})
    (MT N : @Measure ((ℝ≥0 × Ω) × ℝ)
      (@Prod.instMeasurableSpace _ _ (𝓕.rightCont.predictable)
        (inferInstance : MeasurableSpace ℝ)))
    (hMT : MT = M.restrict S)
    (μ : @Measure (ℝ≥0 × Ω) (𝓕.rightCont.predictable))
    (hμ : μ Set.univ < ⊤)
    (hμclock : ∀ A : Set (ℝ≥0 × Ω),
      MeasurableSet[𝓕.rightCont.predictable] A →
        μ A = ((((volume : Measure ℝ).restrict
          (Icc 0 (T : ℝ))).map Real.toNNReal).prod P) A)
    (hN : N = (letI : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.rightCont.predictable
      μ.prod (X.ν.restrict (Iio (0 : ℝ)))))
    (B : ℕ → Set ℝ) (hBm : ∀ k, MeasurableSet (B k))
    (hBmono : Monotone B) (hBcover : (⋃ k, B k) = Set.univ)
    (hLocal : ∀ k, MT ((Set.univ : Set (ℝ≥0 × Ω)) ×ˢ B k) ≠ ∞)
    (hFuture : ∀ (i : ℝ≥0) (A : Set Ω) (C : Set ℝ),
      MeasurableSet[𝓕.rightCont i] A → MeasurableSet C →
      MT ((Set.Ioi i ×ˢ A) ×ˢ C) =
        N ((Set.Ioi i ×ˢ A) ×ˢ C))
    (τ : Ω → ℝ≥0∞) (hτ : IsStoppingTime 𝓕.rightCont τ)
    (q : ℝ) (hq : 0 ≤ q)
    (A : ℕ → Set ℝ)
    (hAm : ∀ n, MeasurableSet (A n))
    (hAneg : ∀ n, A n ⊆ Iio (0 : ℝ))
    (hAanti : Antitone A)
    (hAempty : (⋂ n, A n) = ∅),
    let a : (ℝ≥0 × Ω) → ℝ := fun p =>
      (if p.1 ≤ T then Real.exp (-(q * (p.1 : ℝ))) else 0) *
      (if (p.1 : ℝ≥0∞) ≤ τ p.2 then (1 : ℝ) else 0)
    let Y : ℝ≥0 × Ω → ℝ := fun p => Function.leftLim
      (fun s : ℝ≥0 => x + X.X s p.2 - rightLimit D s p.2) p.1
    let J : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
      (if Y p.1 ∈ Icc (u + δ) v then
        w (Y p.1 + p.2) - w (Y p.1) else 0) -
      (if -1 < p.2 then
        p.2 * (if Y p.1 ∈ Icc (u + δ) v then deriv w (Y p.1) else 0)
        else 0)
    let HS : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
      (if (p.1.1 : ℝ≥0∞) ≤ ruinTime X x D p.1.2 then (1 : ℝ) else 0) * J p
    let GW : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p => a p.1 * HS p
    let JG : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
      (if (p.1.1 : ℝ≥0∞) ≤ ruinTime X x D p.1.2 then (1 : ℝ) else 0) *
      (if Y p.1 ∈ Icc (u + δ) v then
        SpectrallyNegativeLevy.generatorIntegrand w (Y p.1) p.2 else 0)
    let GG : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p => a p.1 * JG p
    Integrable (fun ω =>
      ∫ p, GW ((p.1, ω), p.2) ∂(NX ω)) P ∧
    (∫ ω, (∫ p, GW ((p.1, ω), p.2) ∂(NX ω)) ∂P) =
      (∫ p : ℝ≥0 × Ω,
        a p * (∫ z in Iio (0 : ℝ), JG (p, z) ∂X.ν) ∂μ) ∧
    (letI : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.rightCont.predictable;
      (∫⁻ p : ((ℝ≥0 × Ω) × ℝ),
        ENNReal.ofReal (|GW p|)
        ∂(μ.prod (X.ν.restrict (Iio (0 : ℝ))))) < ⊤) ∧
    (letI : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.rightCont.predictable;
      (∫⁻ p : ((ℝ≥0 × Ω) × ℝ),
        ENNReal.ofReal ((GW p) ^ 2)
        ∂(μ.prod (X.ν.restrict (Iio (0 : ℝ))))) < ⊤) ∧
    (letI : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.rightCont.predictable;
      (∫⁻ p : ((ℝ≥0 × Ω) × ℝ),
        ENNReal.ofReal (|GG p|)
        ∂(μ.prod (X.ν.restrict (Iio (0 : ℝ))))) < ⊤) ∧
    (letI : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.rightCont.predictable;
      (∫⁻ p : ((ℝ≥0 × Ω) × ℝ),
        ENNReal.ofReal ((GG p) ^ 2)
        ∂(μ.prod (X.ν.restrict (Iio (0 : ℝ))))) < ⊤) ∧
    (⨅ n : ℕ, ∫⁻ p : ℝ≥0 × Ω,
      ∫⁻ z in A n, ENNReal.ofReal (|a p * HS (p,z)|) ∂X.ν ∂μ) = 0 ∧
    (⨅ n : ℕ, ∫⁻ p : ℝ≥0 × Ω,
      ∫⁻ z in A n, ENNReal.ofReal ((a p * HS (p,z)) ^ 2) ∂X.ν ∂μ) = 0 ∧
    (⨅ n : ℕ, ∫⁻ p : ℝ≥0 × Ω,
      ∫⁻ z in A n, ENNReal.ofReal (|a p * JG (p,z)|) ∂X.ν ∂μ) = 0 ∧
    Tendsto (fun n : ℕ => ∫⁻ p : ℝ≥0 × Ω,
      ‖a p * (∫ z in A n, JG (p,z) ∂X.ν)‖ₑ ∂
      (((volume : Measure ℝ).restrict (Icc 0 (T : ℝ))).map Real.toNNReal).prod P)
      atTop (𝓝 0) := by
  classical
  intro NX K M hM T S hST MT N hMT μ hμ hμclock hN B hBm hBmono hBcover hLocal hFuture τ hτ q hq A hAm hAneg hAanti hAempty a Y J HS GW JG GG
  have hJump := avram_wave6_04_actual_randomly_stopped_discounted_source_jump_expected_generator_drift X x D hD w C u v δ hw hw_cont hw_neg hu hδ hδone huv hv
    M hM T S hST MT N hMT μ hμ hμclock hN
    B hBm hBmono hBcover hLocal hFuture τ hτ q hq
  have hWeight := avram_wave6_04_original_rightcont_randomly_stopped_discount_weight_predictable (𝓕 := 𝓕) τ hτ q hq T
  have hTaylorEnergy := avram_wave6_04_actual_predictable_contraction_source_product_L1_L2_energy X x D hD w C u v δ hw hw_cont hw_neg hu hδ hδone huv hv μ hμ a hWeight.1 hWeight.2.1
  have hGeneratorEnergy := avram_wave6_04_actual_signed_predictable_generator_product_full_negative_L1_L2_energy X x D hD w C u v δ hw hw_cont hw_neg hu hδ hδone huv hv μ hμ a hWeight.1 hWeight.2.1
  have hTaylorL1 := avram_wave6_04_actual_signed_predictable_contraction_taylor_negative_mark_L1_tail X x D hD w C u v δ hw hw_cont hw_neg hu hδ hδone huv hv μ hμ a hWeight.1 hWeight.2.1 A hAm hAneg hAanti hAempty
  have hTaylorL2 := avram_wave6_04_actual_signed_predictable_contraction_taylor_negative_mark_L2_tail X x D hD w C u v δ hw hw_cont hw_neg hu hδ hδone huv hv μ hμ a hWeight.1 hWeight.2.1 A hAm hAneg hAanti hAempty
  have hGeneratorMarkL1 := avram_wave6_04_actual_signed_predictable_generator_kernel_full_negative_mark_L1_tail X x D hD w C u v δ hw hw_cont hw_neg hu hδ hδone huv hv μ hμ a hWeight.1 hWeight.2.1 A hAm hAneg hAanti hAempty
  have hGeneratorPhysicalL1 := avram_wave6_04_actual_signed_predictable_weight_generator_negative_mark_L1_tail X x D hD w C u v δ hw hw_cont hw_neg hu hδ hδone huv hv
    T A hAm hAneg hAanti hAempty a hWeight.1 hWeight.2.1
  exact ⟨hJump.1, hJump.2, hTaylorEnergy.1, hTaylorEnergy.2, hGeneratorEnergy.1, hGeneratorEnergy.2, hTaylorL1, hTaylorL2, hGeneratorMarkL1, hGeneratorPhysicalL1⟩