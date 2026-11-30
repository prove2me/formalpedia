-- Prove2me | solution 1 for AvramDividend.Classical.avram_chat24_bv_positive_shift_strict_prefix_to_original_stopped_chain
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-12T08:07:30.376834+00:00
-- url     : https://prove2.me/submissions/833a931c-e32e-472c-868f-c344a3c9c95b

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_24.hex_1a.Thm_AvramDividend_Classical_avram_chat24_bv_positive_ruin_compensated_prefix_limit_public
import Theorems.hex_23.hex_5c.Thm_AvramDividend_Classical_avram_chat24_bv_zero_clock_cash_and_kernels_public
import Theorems.hex_4f.hex_ce.Thm_AvramDividend_Classical_avram_chat24_C1_positive_gradient_global_order
import Theorems.hex_20.hex_8d.Thm_AvramDividend_Classical_avram_chat24_endpoint_budget_of_prefix_data
import Theorems.hex_6f.hex_8a.Thm_AvramDividend_Classical_avram_chat24_initial_cash_of_global_order
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (hw_cont : ContinuousOn w (Ici 0)) (hw0 : 0 ≤ w 0)
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 1 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y)
    (x : ℝ) (hx : 0 ≤ x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (hw_nonneg : ∀ ω (t : ℝ≥0), 0 < t →
      (t : ℝ≥0∞) < ruinTime X x D ω →
      0 ≤ w (riskProcess X x D t ω))
    (hjump : ∀ ω (t : ℝ≥0),
      (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) →
      rightLimit D t ω - D t ω ≤
        w (riskProcess X x D t ω) -
          w (riskProcess X x D t ω - (rightLimit D t ω - D t ω)))
    (T : ℝ) (hT : 0 ≤ T) (hTpos : 0 < T)
    (hTop : C = ⊤) (δ : ℝ) (hδ : 0 < δ) :
    let S : ℝ≥0 := ⟨T, hT⟩
    let a : ℝ := min δ 1 / 2
    let b : ℝ := x + δ + T * X.drift + 1
    let τ : Ω → ℝ≥0 := fun ω =>
      (min (ruinTime X x D ω) (S : ℝ≥0∞)).toNNReal
    let Y : ℝ≥0 × Ω → ℝ := fun p => Function.leftLim
      (fun s : ℝ≥0 => (x + δ) + X.X s p.2 - rightLimit D s p.2) p.1
    let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω =>
      ((Measure.count.restrict {u : ℝ≥0 | 0 < u ∧ X.X u ω -
        Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u, X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
    let H : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
      if (p.1.1 : ℝ≥0∞) ≤ (τ p.1.2 : ℝ≥0∞) ∧
          Y p.1 ∈ Icc a b ∧ p.2 < 0 then
        Real.exp (-(q * (p.1.1 : ℝ))) *
          (w (Y p.1 + p.2) - w (Y p.1)) else 0
    let μ : Measure ℝ≥0 :=
      (((volume : Measure ℝ).restrict (Icc 0 T)).map Real.toNNReal)
    (∀ᵐ ω ∂P, ∀ B : ℝ≥0, 0 < B → B ≤ S →
      (B : ℝ≥0∞) < ruinTime X x D ω →
      (∫⁻ t in Ico (0 : ℝ) (B : ℝ),
        ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal +
        Real.exp (-(q * (B : ℝ))) * w (riskProcess X x D B ω + δ) ≤
      w (x + δ) +
        (∫ p, if (p.1 : ℝ≥0∞) ≤ (B : ℝ≥0∞) ∧
            Y (p.1, ω) ∈ Icc a b ∧ p.2 < 0 then
          Real.exp (-(q * (p.1 : ℝ))) *
            (w (Y (p.1, ω) + p.2) - w (Y (p.1, ω))) else 0 ∂(NX ω)) +
        (∫ t, if (t : ℝ≥0∞) ≤ (B : ℝ≥0∞) ∧ Y (t, ω) ∈ Icc a b then
          Real.exp (-(q * (t : ℝ))) *
            (X.drift * deriv w (Y (t, ω)) - q * w (Y (t, ω))) else 0 ∂μ)) →
    ∀ᵐ ω ∂P,
      (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iio T,
        ENNReal.ofReal (Real.exp (-(q * t)))
          ∂(dividendMeasure D ω)).toReal +
        (if (S : ℝ≥0∞) < ruinTime X x D ω then
          Real.exp (-(q * T)) * w (riskProcess X x D S ω + δ)
         else 0) ≤ w (x + δ) +
        (∫ p, H ((p.1, ω), p.2) ∂(NX ω)) +
        (∫ t, if (t : ℝ≥0∞) ≤ (τ ω : ℝ≥0∞) ∧ Y (t, ω) ∈ Icc a b then
          Real.exp (-(q * (t : ℝ))) *
            (X.drift * deriv w (Y (t, ω)) - q * w (Y (t, ω))) else 0 ∂μ) := by 
  intro S a b τ Y NX H μ
  simp only [add_assoc]
  intro hprefix
  have hcontact := avram_chat24_bv_positive_ruin_compensated_prefix_limit_public
    X hX hBV q hq w C hC hw_cont hw0 hw_neg hw_smooth hw_grad
    x hx hxc D hD hw_nonneg hjump T hT hTpos hTop δ hδ
  have hzero := avram_chat24_bv_zero_clock_cash_and_kernels_public
    X hX hBV q hq w C hC hw_cont hw0 hw_neg hw_smooth hw_grad
    x hx hxc D hD hw_nonneg hjump T hT hTpos hTop δ hδ
  obtain ⟨hm, hn⟩ := avram_chat24_C1_positive_gradient_global_order w hw_cont hw0 hw_neg
    (hw_smooth.mono (fun y hy => ⟨hy, by simp [hTop]⟩))
    (fun y hy => hw_grad y hy (by simp [hTop]))
  filter_upwards [hprefix, hcontact, hzero] with ω hp hc hz
  apply avram_chat24_endpoint_budget_of_prefix_data (ruinTime X x D ω) S
    (w (x + δ)) _ _ _ _ (show 0 < S from hTpos) hp hc
  · intro hr0
    obtain ⟨hcash, hR⟩ := hz hr0
    rw [hR, add_zero]
    exact hcash.trans (avram_chat24_initial_cash_of_global_order w hm hn x hx δ
      (le_of_lt hδ) _ (by
        simpa only [riskProcess, X.X_zero, hD.1.1.1 ω, add_zero, sub_zero] using
          hjump ω 0 (Or.inl rfl)))
  · intro hs
    apply congrArg (fun A : Set ℝ =>
      (∫⁻ t in A, ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal)
    ext t
    constructor
    · intro ht
      exact ⟨ht.1.1, ht.2⟩
    · intro ht
      refine ⟨⟨ht.1, Or.inr ?_⟩, ht.2⟩
      have hb : ENNReal.ofReal t ≤ (S : ℝ≥0∞) := by
        simpa only [ENNReal.ofReal_coe_nnreal] using
          (ENNReal.ofReal_le_ofReal (le_of_lt ht.2))
      exact lt_of_le_of_lt hb hs
