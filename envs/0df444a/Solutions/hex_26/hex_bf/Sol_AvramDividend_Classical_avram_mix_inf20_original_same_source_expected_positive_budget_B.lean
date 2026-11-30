-- Prove2me | solution 1 for AvramDividend.Classical.avram_mix_inf20_original_same_source_expected_positive_budget_B
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-18T16:01:33.659208+00:00
-- url     : https://prove2.me/submissions/00fb340e-5d9a-44c7-b71a-08bf999217e6
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_9e.hex_7a.Thm_AvramDividend_Classical_avram_mix_inf20_original_physical_five_signed_ito_components
import Theorems.hex_9a.hex_0e.Thm_AvramDividend_Classical_avram_mix_inf15_supported_mean_zero_event_budget
import Theorems.hex_1c.hex_02.Thm_AvramDividend_Classical_avram_p4_f12_stopped_nonnegative_clock_zero_event_measurable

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
    (hBV : ¬ X.BoundedVariation) (hν : X.ν ≠ 0) (hσ : X.σ ≠ 0)
    (q : ℝ) (hq : 0 < q) (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (hw0 : 0 ≤ w 0) (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0)
    (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (hw_nonneg : ∀ ω (t : ℝ≥0), 0 < t →
      (t : ℝ≥0∞) < ruinTime X x D ω →
      0 ≤ w (riskProcess X x D t ω))
    (hjump : ∀ ω (t : ℝ≥0),
      (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) →
      rightLimit D t ω - D t ω ≤
        w (riskProcess X x D t ω) -
          w (riskProcess X x D t ω - (rightLimit D t ω - D t ω)))
    (n : ℕ) (hn : 0 < n) (τ : Ω → ℝ≥0)
    (hτeq : ∀ ω, τ ω = (min (ruinTime X x D ω) (n : ℝ≥0∞)).toNNReal)
    (hτstop : IsStoppingTime 𝓕.rightCont (fun ω => (τ ω : WithTop ℝ≥0)))
    (σ : ℕ → Ω → ℝ≥0) (F : ℕ → Ω → ℝ)
    (hσstop : ∀ k, IsStoppingTime 𝓕.rightCont
      (fun ω => (σ k ω : WithTop ℝ≥0)))
    (hσle : ∀ k ω, σ k ω ≤ τ ω)
    (hFsource : ∀ k ω, F k ω =
      Real.exp (-(q * (σ k ω : ℝ))) *
        w (if σ k ω = 0 ∨
              (σ k ω : ℝ≥0∞) < ruinTime X x D ω then
            x + X.X (σ k ω) ω - rightLimit D (σ k ω) ω
          else riskProcess X x D (σ k ω) ω) +
      (∫⁻ s in paymentTimes (ruinTime X x D ω) ∩ Iic (σ k ω : ℝ),
        ENNReal.ofReal (Real.exp (-(q * s)))
        ∂(dividendMeasure D ω)).toReal)
    (hFI : ∀ k, Integrable (F k) P)
    (hInfiniteActivity : X.ν (Iio (0 : ℝ)) = ⊤) :
    ∀ k, (∫ ω in {ω : Ω | σ k ω ≠ 0}, F k ω ∂P) ≤
      w x * (P {ω : Ω | σ k ω ≠ 0}).toReal := by
  classical
  letI : IsProbabilityMeasure P := X.isProbability
  intro k
  let A : Set Ω := {ω : Ω | σ k ω ≠ 0}
  have hA : MeasurableSet A := by
    simpa [A, Set.compl_setOf] using
      (avram_p4_f12_stopped_nonnegative_clock_zero_event_measurable
        𝓕 (σ k) (hσstop k)).compl
  obtain ⟨Mc, Ms, Ml, G, R, hMcI, hMsI, hMlI,
    hMcMean, hMsMean, hMlMean, hMcOff, hMsOff, hMlOff,
    hGneg, hRneg, hLedger⟩ :=
    (avram_mix_inf20_original_physical_five_signed_ito_components
      X hX hBV hν hσ q hq w C hC hw0 hw_cont hw_neg
      hw_smooth hw_gen hw_grad x hx hxc D hD hw_nonneg
      hjump n hn τ hτeq hτstop σ F hσstop hσle
      hFsource hFI hInfiniteActivity) k
  let M : Ω → ℝ := fun ω => Mc ω + Ms ω + Ml ω
  have hMI : Integrable M P := (hMcI.add hMsI).add hMlI
  have hMean : (∫ ω, M ω ∂P) = 0 := by
    have h12 : (∫ ω, Mc ω + Ms ω ∂P) =
        (∫ ω, Mc ω ∂P) + (∫ ω, Ms ω ∂P) := by
      simpa only [Pi.add_apply] using (integral_add hMcI hMsI)
    have h123 : (∫ ω, Mc ω + Ms ω + Ml ω ∂P) =
        (∫ ω, Mc ω + Ms ω ∂P) + (∫ ω, Ml ω ∂P) := by
      simpa only [Pi.add_apply] using
        (integral_add (hMcI.add hMsI) hMlI)
    calc
      (∫ ω, M ω ∂P) =
          (∫ ω, Mc ω + Ms ω ∂P) + (∫ ω, Ml ω ∂P) := h123
      _ = ((∫ ω, Mc ω ∂P) + (∫ ω, Ms ω ∂P)) +
          (∫ ω, Ml ω ∂P) := by rw [h12]
      _ = 0 := by simp [hMcMean, hMsMean, hMlMean]
  have hOff : ∀ᵐ ω ∂P, ω ∉ A → M ω = 0 := by
    filter_upwards [hMcOff, hMsOff, hMlOff] with ω hc hs hl
    intro hω
    have hZero : σ k ω = 0 := by simpa [A] using hω
    simp [M, hc hZero, hs hZero, hl hZero]
  have hBound : ∀ᵐ ω ∂P, F k ω ≤ w x + M ω := by
    filter_upwards [hLedger, hGneg, hRneg] with ω hledger hg hr
    dsimp [M]
    linarith
  exact avram_mix_inf15_supported_mean_zero_event_budget
    A hA (w x) (F k) M (hFI k) hMI hMean hOff hBound
