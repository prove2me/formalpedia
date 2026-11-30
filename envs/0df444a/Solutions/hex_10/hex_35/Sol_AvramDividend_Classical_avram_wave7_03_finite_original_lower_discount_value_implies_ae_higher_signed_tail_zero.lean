-- Prove2me | solution 1 for AvramDividend.Classical.avram_wave7_03_finite_original_lower_discount_value_implies_ae_higher_signed_tail_zero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-03T00:05:31.178569+00:00
-- url     : https://prove2.me/submissions/9a4139b4-6a1b-46c8-98ba-6cb891d5f36c

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Exponential
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_a5.hex_97.Thm_AvramDividend_Classical_avram_wave7_03_original_dividendValue_antitone_discount
import Theorems.hex_fd.hex_64.Thm_AvramDividend_Classical_avram_wave7_03_general_original_value_finite_iff_genuine_signed_L1_and_pathwise_finite
import Theorems.hex_a6.hex_d2.Thm_AvramDividend_Classical_avram_wave7_03_pathwise_original_full_cash_finite_iff_signed_stieltjes_integrable
import Theorems.hex_c9.hex_4f.Thm_AvramDividend_Classical_avram_wave7_03_original_unrestricted_integrable_signed_stieltjes_tail_tendsto_zero
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open AvramDividend.Classical
noncomputable section

/-- Finite original dividend value at a lower discount forces genuine signed
    Stieltjes pre-ruin future tails to vanish at every stronger discount. -/
/- Fresh proof snapshot following earlier terminal storage rejection. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ)
    (hD : IsDividendStrategy 𝓕 D)
    (q₁ q₂ : ℝ) (hq : q₁ ≤ q₂)
    (hFinite : dividendValue X q₁ x D < ⊤) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ =>
        ∫ t in paymentTimes (ruinTime X x D ω) ∩ Ioi (n : ℝ),
          Real.exp (-(q₂ * t)) ∂(dividendMeasure D ω))
        atTop (𝓝 0) := by
  have hFinite₂ : dividendValue X q₂ x D < ⊤ :=
    lt_of_le_of_lt
      (avram_wave7_03_original_dividendValue_antitone_discount
        X x D q₁ q₂ hq) hFinite
  have hAeCash : ∀ᵐ ω ∂P,
      (∫⁻ t in paymentTimes (ruinTime X x D ω),
        ENNReal.ofReal (Real.exp (-(q₂ * t)))
          ∂(dividendMeasure D ω)) < ⊤ :=
    ((avram_wave7_03_general_original_value_finite_iff_genuine_signed_L1_and_pathwise_finite
      X x D hD q₂).mp hFinite₂).2
  filter_upwards [hAeCash] with ω hω
  exact
    avram_wave7_03_original_unrestricted_integrable_signed_stieltjes_tail_tendsto_zero
      X x D ω q₂
      ((avram_wave7_03_pathwise_original_full_cash_finite_iff_signed_stieltjes_integrable
        X x D hD ω q₂).mp hω)
