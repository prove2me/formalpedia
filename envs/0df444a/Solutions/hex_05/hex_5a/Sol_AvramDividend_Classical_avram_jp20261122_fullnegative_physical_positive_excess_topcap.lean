-- Prove2me | solution 1 for AvramDividend.Classical.avram_jp20261122_fullnegative_physical_positive_excess_topcap
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-22T22:49:35.22209+00:00
-- url     : https://prove2.me/submissions/015d619b-6a3c-450a-91c7-8a909896513c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Definitions.hex_33.hex_b0.Def_AvramDividend_Classical_avram_p4_h_gaussian_intrinsic_truncated_residual
import Theorems.hex_c4.hex_7d.Thm_AvramDividend_Classical_avram_jp20261122_topcap_trueclock_zero_fullreward_and_nonlinear_J
import Theorems.hex_d3.hex_40.Thm_AvramDividend_Classical_avram_jp20261122_topcap_positive_clock_masked_fullnegative_gaussian_excess
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal BigOperators Topology
noncomputable section

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing) (hBV : ¬ X.BoundedVariation) (hν : X.ν
    ≠ 0) (hσ : X.σ ≠ 0) (q : ℝ) (hq : 0 < q) (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C) (hw0 : 0 ≤ w 0) (hw_cont : ContinuousOn w (Ici 0)) (hw_neg : ∀ y < 0, w y = 0) (hw_smooth
    : ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C}) (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤
    0) (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y) (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C) (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (hw_nonneg : ∀ ω (t : ℝ≥0), 0 < t → (t : ℝ≥0∞) < ruinTime X x D ω → 0 ≤ w (riskProcess X x D t ω)) (hjump : ∀ ω (t : ℝ≥0), (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) →
    rightLimit D t ω - D t ω ≤ w (riskProcess X x D t ω) - w (riskProcess X x D t ω - (rightLimit D t ω - D t ω))) (n : ℕ) (hn : 0 < n) (σ : Ω → ℝ≥0) (hσstop :
    IsStoppingTime 𝓕.rightCont (fun ω => (σ ω : WithTop ℝ≥0))) (hσbound : ∀ ω, σ ω ≤ (n : ℝ≥0)) (hσclip : ∀ ω, σ ω ≤ (min (ruinTime X x D ω) (n : ℝ≥0∞)).toNNReal) (F : Ω
    → ℝ) (hFsource : ∀ ω, F ω = Real.exp (-(q * (σ ω : ℝ))) * w (if σ ω = 0 ∨ (σ ω : ℝ≥0∞) < ruinTime X x D ω then x + X.X (σ ω) ω - rightLimit D (σ ω) ω else riskProcess
    X x D (σ ω) ω) + (∫⁻ s in paymentTimes (ruinTime X x D ω) ∩ Iic (σ ω : ℝ), ENNReal.ofReal (Real.exp (-(q * s))) ∂(dividendMeasure D ω)).toReal) (hFI : Integrable F P)
    (hFiniteActivity : X.ν (Iio (0 : ℝ)) ≠ ⊤) (hTop : C = ⊤) :
    let Y : ℝ≥0 × Ω → ℝ := fun p => Function.leftLim (fun r : ℝ≥0 => x + X.X r p.2 - rightLimit D r p.2) p.1
    let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω => ((Measure.count.restrict {t : ℝ≥0 | 0 < t ∧ X.X t ω - Function.leftLim (fun r : ℝ≥0 => X.X r ω) t ≠ 0}).map (fun t : ℝ≥0 => (t,
      X.X t ω - Function.leftLim (fun r : ℝ≥0 => X.X r ω) t)))
    let μT : Measure ℝ≥0 := ((volume : Measure ℝ).restrict (Icc 0 (n : ℝ))).map Real.toNNReal
    let H : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p => if 0 < p.1.1 ∧ p.1.1 ≤ σ p.1.2 ∧ (p.1.1 : ℝ≥0∞) ≤ ruinTime X x D p.1.2 ∧ 0 ≤ Y p.1 ∧ ENNReal.ofReal (Y p.1) ≤ C ∧ p.2 < 0 then
      Real.exp (-(q * (p.1.1 : ℝ))) * (w (Y p.1 + p.2) - w (Y p.1)) else 0
    let J : Ω → ℝ := fun ω => (∫ p, H ((p.1, ω), p.2) ∂(NX ω)) - (∫ t, ∫ z, H ((t, ω), z) ∂(X.ν.restrict (Iio (0 : ℝ))) ∂μT)
    ∀ (A : Set Ω), MeasurableSet[𝓕.rightCont 0] A →
      ∀ ε : ℝ, 0 < ε →
      ∃ (R : ℝ≥0 → Ω → ℝ)
        (S : Finset ℕ) (a b : ℕ → ℝ≥0)
        (WG : ℕ → Ω → ℝ) (L : ℝ) (G : Ω → ℝ),
        (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
          Tendsto (fun j : ℕ =>
            avram_p4_h_gaussian_intrinsic_truncated_residual X j t ω)
            atTop (𝓝 (R t ω))) ∧
        (∀ i ∈ S, a i ≤ b i ∧ b i ≤ (n : ℝ≥0)) ∧
        (∀ i ∈ S, Measurable[𝓕.rightCont (a i)] (WG i)) ∧
        0 ≤ L ∧ (∀ i ∈ S, ∀ ω, ‖WG i ω‖ ≤ L) ∧
        (∀ ω, G ω = ∑ i ∈ S,
          (if σ ω ≤ a i then 0 else WG i ω) *
            (R (b i) ω - R (a i) ω)) ∧
        IntegrableOn G A P ∧ IntegrableOn J A P ∧
        (∫ ω in A, G ω ∂P) = 0 ∧
        (∫ ω in A, J ω ∂P) = 0 ∧
        IntegrableOn (fun ω => max (F ω - w x - G ω - J ω) 0) A P ∧
        (∫ ω in A, max (F ω - w x - G ω - J ω) 0 ∂P) ≤ ε := by
  classical
  letI : IsProbabilityMeasure P := X.isProbability
  intro Y NX μT H J A hA ε hε
  obtain ⟨R, S, a, b, WG, L, G, hR, hS, hWG, hL, hBound,
      hGdef, hGI, hJI, hGmean, hJmean, hPositive⟩ :=
    avram_jp20261122_topcap_positive_clock_masked_fullnegative_gaussian_excess
      X hX hBV hν hσ q hq w C hC hw0 hw_cont hw_neg
      hw_smooth hw_gen hw_grad x hx hxc D hD hw_nonneg hjump
      n hn σ hσstop hσbound hσclip F hFsource hFI hFiniteActivity hTop
      A hA ε hε
  have hFJzero : ∀ ω : Ω, σ ω = 0 → F ω ≤ w x ∧ J ω = 0 := by
    exact avram_jp20261122_topcap_trueclock_zero_fullreward_and_nonlinear_J
      X hX hBV hν hσ q hq w C hC hw0 hw_cont hw_neg
      hw_smooth hw_gen hw_grad x hx hxc D hD hw_nonneg hjump
      n hn σ hσstop hσbound hσclip F hFsource hFI hFiniteActivity hTop
  have hGzero : ∀ ω : Ω, σ ω = 0 → G ω = 0 := by
    intro ω hzero
    rw [hGdef ω]
    apply Finset.sum_eq_zero
    intro i hi
    have hza : σ ω ≤ a i := by
      rw [hzero]
      exact zero_le
    simp [hza]
  have hExZero : ∀ ω : Ω, σ ω = 0 →
      max (F ω - w x - G ω - J ω) 0 = 0 := by
    intro ω hzero
    obtain ⟨hFle, hJzero⟩ := hFJzero ω hzero
    rw [hGzero ω hzero, hJzero]
    have hNonpos : F ω - w x - 0 - 0 ≤ (0 : ℝ) := by
      linarith only [hFle]
    exact max_eq_right hNonpos
  have hExInt :
      IntegrableOn (fun ω => max (F ω - w x - G ω - J ω) 0) A P := by
    have hAffine : Integrable
        (fun ω => F ω - w x - G ω - J ω) (P.restrict A) := by
      exact (((hFI.integrableOn.sub integrableOn_const).sub hGI).sub hJI)
    exact hAffine.pos_part
  have hExIntegral :
      (∫ ω in A, max (F ω - w x - G ω - J ω) 0 ∂P) =
      (∫ ω in A, (if σ ω ≠ 0 then
        max (F ω - w x - G ω - J ω) 0 else 0) ∂P) := by
    apply integral_congr_ae
    filter_upwards [] with ω
    by_cases hzero : σ ω = 0
    · simp [hzero, hExZero ω hzero]
    · simp [hzero]
  exact ⟨R, S, a, b, WG, L, G,
    hR, hS, hWG, hL, hBound, hGdef,
    hGI, hJI, hGmean, hJmean, hExInt,
    hExIntegral.le.trans hPositive⟩
