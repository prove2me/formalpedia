-- Prove2me | solution 1 for AvramDividend.Classical.avram_wave6_04_actual_randomstop_discounted_C2_negative_jump_pathwise_L1_from_true_source_clock
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-02T00:26:20.575777+00:00
-- url     : https://prove2.me/submissions/b6cb7a02-1ce3-4189-9711-c289ed33aa11

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_7b.hex_97.Thm_AvramDividend_Classical_avram_wave6_04_original_rightcont_randomly_stopped_discount_weight_predictable
import Theorems.hex_0e.hex_06.Thm_AvramDividend_Classical_avram_wave5_03b_actual_ruin_stopped_full_negative_C2_taylor_predictable_L1_L2
import Theorems.hex_10.hex_f8.Thm_AvramDividend_Classical_avram_wave5_03b_actual_bounded_predictable_weight_source_product_generator_drift_eq
import Theorems.hex_f0.hex_4c.Thm_AvramDividend_Classical_avram_wave5_03_any_true_predictable_clock_original_initial_source_compensator_rectangle
import Theorems.hex_85.hex_79.Thm_AvramDividend_Classical_avram_wave4_p1_sigma_finite_marked_predictable_measure_unique
import Theorems.hex_ce.hex_d1.Thm_AvramDividend_Classical_avram_wave5_02c_deterministic_horizon_mask_rightcont_predictable
import Theorems.hex_88.hex_6f.Thm_AvramDividend_Classical_avram_wave6_04_actual_discounted_ruinstopped_C2_source_jump_fibres_integrable_ae_from_global_L1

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
    (q : ℝ) (hq : 0 ≤ q),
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
    ∀ᵐ ω ∂P, Integrable
      (fun p : ℝ≥0 × ℝ => GW ((p.1, ω), p.2)) (NX ω) := by
  classical
  intro NX K M hM T S hST MT N hMT μ hμ hμclock hN
    B hBm hBmono hBcover hLocal hFuture τ hτ q hq a Y J HS GW
  have hWeight :=
    avram_wave6_04_original_rightcont_randomly_stopped_discount_weight_predictable
      (𝓕 := 𝓕) τ hτ q hq T
  obtain ⟨hHSm, _, _⟩ :=
    avram_wave5_03b_actual_ruin_stopped_full_negative_C2_taylor_predictable_L1_L2
      X x D hD w C u v δ hw hw_cont hw_neg hu hδ hδone huv hv μ hμ
  letI : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.rightCont.predictable
  have haLift : Measurable (fun p : ((ℝ≥0 × Ω) × ℝ) => a p.1) :=
    hWeight.1.comp measurable_fst
  have hGWm : Measurable[(𝓕.rightCont.predictable).prod
      (inferInstance : MeasurableSpace ℝ)] GW := haLift.mul hHSm
  have hGWiProd :=
    (avram_wave5_03b_actual_bounded_predictable_weight_source_product_generator_drift_eq
      X x D hD w C u v δ hw hw_cont hw_neg hu hδ hδone huv hv
      μ hμ a hWeight.1 1 hWeight.2.1).1
  have hGWiN : Integrable GW N := by
    rw [hN]
    exact hGWiProd
  have hBot : ∀ (A : Set Ω) (C' : Set ℝ),
      MeasurableSet[𝓕.rightCont 0] A → MeasurableSet C' →
      MT (({(0 : ℝ≥0)} ×ˢ A) ×ˢ C') =
        N (({(0 : ℝ≥0)} ×ˢ A) ×ˢ C') := by
    intro A C' hA hC
    rw [hN]
    exact
      avram_wave5_03_any_true_predictable_clock_original_initial_source_compensator_rectangle
        X K (by intro ω; rfl) M hM S MT hMT T μ hμclock A hA C' hC
  have hMTN : MT = N :=
    avram_wave4_p1_sigma_finite_marked_predictable_measure_unique
      𝓕.rightCont MT N B hBm hBmono hBcover hLocal hBot hFuture
  have hGWiMT : Integrable GW MT := by
    simpa only [hMTN] using hGWiN
  have hSm : MeasurableSet[(@Prod.instMeasurableSpace _ _
      (𝓕.rightCont.predictable) (inferInstance : MeasurableSpace ℝ))] S := by
    rw [hST]
    exact avram_wave5_02c_deterministic_horizon_mask_rightcont_predictable 𝓕 T
  have hSupp : S.indicator GW = GW := by
    funext p
    rw [hST]
    by_cases hp : p.1.1 ≤ T
    · simp [Set.indicator, hp]
    · have ha0 : a p.1 = 0 := hWeight.2.2 p.1 (lt_of_not_ge hp)
      simp [Set.indicator, hp, GW, ha0]
  have hGWiM : Integrable GW M := by
    have hRestr : Integrable GW (M.restrict S) := by
      rw [← hMT]
      exact hGWiMT
    have hInd := (integrable_indicator_iff hSm).2 hRestr
    simpa only [hSupp] using hInd
  exact
    avram_wave6_04_actual_discounted_ruinstopped_C2_source_jump_fibres_integrable_ae_from_global_L1
      X x D hD w C u v δ hw hw_cont hw_neg hu hδ hδone huv hv
      τ hτ q hq T M hM hGWm hGWiM