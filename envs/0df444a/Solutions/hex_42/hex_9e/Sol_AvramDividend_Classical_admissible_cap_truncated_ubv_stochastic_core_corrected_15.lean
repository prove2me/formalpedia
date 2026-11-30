-- Prove2me | solution 15 for AvramDividend.Classical.admissible_cap_truncated_ubv_stochastic_core_corrected
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T20:38:00.345048+00:00
-- url     : https://prove2.me/submissions/553c4987-c01c-44da-9586-1fcefd86f836

import Mathlib
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_91.hex_e2.Thm_AvramDividend_Classical_avram_locmoll_cap_extension
import Theorems.hex_cc.hex_3b.Thm_AvramDividend_Classical_avram_locmoll_convolution_regularisation
import Theorems.hex_4c.hex_e7.Thm_AvramDividend_Classical_avram_locmoll_generator_convolution_hjb
import Theorems.hex_e9.hex_cc.Thm_AvramDividend_Classical_avram_locmoll_lower_strip_dividend_loss
import Theorems.hex_51.hex_f8.Thm_AvramDividend_Classical_avram_locmoll_normalised_kernel
import Theorems.hex_a6.hex_7e.Thm_AvramDividend_Classical_avram_locmoll_restricted_secant_convolution
import Theorems.hex_07.hex_46.Thm_AvramDividend_Classical_avram_locmoll_smooth_band_stopped_cash_bound
import Theorems.hex_07.hex_0d.Thm_AvramDividend_Classical_avram_locmoll_strict_band_clock_family
import Theorems.hex_b3.hex_11.Thm_AvramDividend_Classical_avram_wave3_04_allCap_admissible_initial_capital_nonneg
import Theorems.hex_1b.hex_80.Thm_AvramDividend_Classical_avram_wave5_05_corrected_ubv_zeroCap_or_zeroHorizon
import Theorems.hex_14.hex_59.Thm_AvramDividend_Classical_avram_wave6_08_corrected_ubv_zero_initial_all_caps_exact_stieltjes_bound
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy

open MeasureTheory Set
open scoped NNReal ENNReal
open AvramDividend.Classical
open Filter
open scoped Topology
set_option autoImplicit false

/-- Apply the proved mollified reserve-band verification to the separate HJB inequalities. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞)
    (hw0 : 0 ≤ w 0)
    (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0)
    (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y)
    (x : ℝ) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (hw_nonneg : ∀ ω (t : ℝ≥0), 0 < t →
      (t : ℝ≥0∞) < ruinTime X x D ω →
      0 ≤ w (riskProcess X x D t ω))
    (hjump : ∀ ω (t : ℝ≥0),
      (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) →
      rightLimit D t ω - D t ω ≤
        w (riskProcess X x D t ω) -
          w (riskProcess X x D t ω - (rightLimit D t ω - D t ω)))
    (T : ℝ) (hT : 0 ≤ T) :
    (∫⁻ ω, ∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic T,
      ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω) ∂P) ≤
      ENNReal.ofReal (w x) := by
  have hx := avram_wave3_04_allCap_admissible_initial_capital_nonneg X x C hxc D hD
  by_cases hc : C = 0
  · exact avram_wave5_05_corrected_ubv_zeroCap_or_zeroHorizon
      X hX hBV q hq w C hw0 hw_cont hw_neg hw_smooth hw_gen hw_grad
      x hxc D hD hw_nonneg hjump T hT (Or.inl hc)
  have hC : 0 < C := pos_iff_ne_zero.mpr hc
  by_cases hz : x = 0
  · subst x
    exact avram_wave6_08_corrected_ubv_zero_initial_all_caps_exact_stieltjes_bound
      X hBV q w C hw0 hw_cont hw_smooth hw_grad D hD hjump T hT
  have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hz)
  apply ENNReal.le_of_forall_pos_le_add
  intro η hη _
  have hηreal : 0 < (η : ℝ) := hη
  obtain ⟨δ, R, θ, hband, hslack, hd, hR, hθle, hprefix, hstop, hm, hlim⟩ :=
    avram_locmoll_strict_band_clock_family
      X hX hBV q C x hxpos hxc D hD T hT (η : ℝ) hηreal
  have hb (k : ℕ) :
      (∫⁻ ω, ∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (θ k ω : ℝ),
        ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω) ∂P) ≤
          ENNReal.ofReal (w x + (η : ℝ)) := by
    obtain ⟨hδ, hδx, hxR⟩ := hband k
    obtain ⟨V, hVeq, hVzero, hVnonneg, hVmono, hVsec⟩ :=
      avram_locmoll_cap_extension C hC w hw_cont hw0 hw_neg
        (hw_smooth.of_le (by norm_num)) hw_grad
    obtain ⟨ρ, hρI, hnorm, hρpos, hsupport, hρsmooth, hρcompact⟩ :=
      avram_locmoll_normalised_kernel (δ k) hδ
    obtain ⟨hI, hg, hmono, hnonneg, hzero, hgrad, hle⟩ :=
      avram_locmoll_convolution_regularisation V ρ (δ k) hδ
        hVmono hVnonneg hVzero hVsec hρI hnorm hρpos hsupport
        hρsmooth hρcompact
    let g : ℝ → ℝ := fun y => ∫ r, ρ r * V (y - r)
    have hgEq (y : ℝ) : g y = ∫ r, ρ r * V (y - r) := rfl
    have hgx : g x ≤ w x := (hle x).trans (le_of_eq (hVeq x hxc))
    have hgen := avram_locmoll_generator_convolution_hjb X q w V ρ C hC
        (δ k) hδ hw_smooth hw_gen hVeq hVmono hVnonneg hVzero hρI
        hnorm hρpos hsupport hρsmooth hρcompact hI hg
    have hs : ∀ a b : ℝ, δ k ≤ b → b ≤ a →
        a - b ≤ g a - g b := by
      intro a b hb hba
      have h := avram_locmoll_restricted_secant_convolution
        volume ρ V (δ k / 3) b a a (by linarith)
        (by linarith) hba le_rfl hρI hnorm hρpos hsupport
        (fun u v hu huv _ => hVsec u v hu huv) (hI b) (hI a)
      rw [← hgEq a, ← hgEq b] at h
      exact h
    have hloss : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
        a - b ≤ g a - g b + δ k := by
      intro a b hb hba
      exact avram_locmoll_lower_strip_dividend_loss
        g (δ k) hδ.le hmono
        (fun u v hu huv => hs v u hu huv) a b hb hba
    exact (avram_locmoll_smooth_band_stopped_cash_bound
      X hX hBV q hq C hC x hxpos hxc D hD T hT (δ k) (R k)
      hδ hδx hxR (θ k) (hθle k) (hprefix k) (hstop k) g hg hnonneg hzero
      hgrad hgen hs hloss).trans
      (ENNReal.ofReal_le_ofReal (add_le_add hgx (hslack k)))
  let F : ℕ → Ω → ℝ≥0∞ := fun k ω =>
    ∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (θ k ω : ℝ),
      ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)
  let V : Ω → ℝ≥0∞ := fun ω =>
    ∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic T,
      ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)
  change (∫⁻ ω, V ω ∂P) ≤ _
  have heq : ∀ᵐ ω ∂P, V ω = liminf (fun k => F k ω) atTop := by
    filter_upwards [hlim] with ω hω
    exact hω.liminf_eq.symm
  calc
    (∫⁻ ω, V ω ∂P) ≤ liminf (fun k => ∫⁻ ω, F k ω ∂P) atTop := by
      rw [lintegral_congr_ae heq]
      exact lintegral_liminf_le' hm
    _ ≤ ENNReal.ofReal (w x + (η : ℝ)) :=
      Filter.liminf_le_of_frequently_le (Filter.Eventually.of_forall hb).frequently
    _ ≤ ENNReal.ofReal (w x) + η := by
      have h : ENNReal.ofReal (w x + (η : ℝ)) ≤
          ENNReal.ofReal (w x) + ENNReal.ofReal (η : ℝ) :=
        ENNReal.ofReal_add_le
      simpa using h
