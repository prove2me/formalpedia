-- Prove2me | solution 1 for AvramDividend.Classical.avram_limit2_arbitrary_cofinal_closed_horizon_exhaustion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-05T12:09:32.978097+00:00
-- url     : https://prove2.me/submissions/3d17ad77-6243-449e-9dd5-1e48d005c5f7

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_3b.hex_73.Thm_AvramDividend_Classical_dividendValue_eq_iSup_truncated

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set
open scoped NNReal ENNReal
open AvramDividend.Classical

/-- Any cofinal deterministic real horizon family exhausts genuine original
    perpetual closed-ruin Stieltjes cash, including every finite atom. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (q x : ℝ)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissible X x D)
    (T : ℕ → ℝ) (hT : ∀ a : ℝ, ∃ k : ℕ, a ≤ T k) :
    dividendValue X q x D =
      ⨆ k : ℕ,
        ∫⁻ ω, ∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (T k),
          ENNReal.ofReal (Real.exp (-(q * t)))
            ∂(dividendMeasure D ω) ∂P := by
  classical
  let closed : ℕ → ℝ≥0∞ := fun n =>
    ∫⁻ ω, ∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (n : ℝ),
      ENNReal.ofReal (Real.exp (-(q * t)))
        ∂(dividendMeasure D ω) ∂P
  let general : ℕ → ℝ≥0∞ := fun k =>
    ∫⁻ ω, ∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (T k),
      ENNReal.ofReal (Real.exp (-(q * t)))
        ∂(dividendMeasure D ω) ∂P
  have hClosed (n : ℕ) : closed n ≤ ⨆ k : ℕ, general k := by
    obtain ⟨k, hk⟩ := hT (n : ℝ)
    have hIncl : closed n ≤ general k := by
      dsimp [closed, general]
      apply lintegral_mono
      intro ω
      apply lintegral_mono_set
      intro t ht
      exact ⟨ht.1, le_trans ht.2 hk⟩
    exact hIncl.trans (le_iSup general k)
  have hGeneral (k : ℕ) : general k ≤ ⨆ n : ℕ, closed n := by
    obtain ⟨n, hn⟩ := exists_nat_gt (T k)
    have hIncl : general k ≤ closed n := by
      dsimp [general, closed]
      apply lintegral_mono
      intro ω
      apply lintegral_mono_set
      intro t ht
      exact ⟨ht.1, le_trans ht.2 (le_of_lt hn)⟩
    exact hIncl.trans (le_iSup closed n)
  rw [dividendValue_eq_iSup_truncated X q x D hD]
  change (⨆ n : ℕ, closed n) = ⨆ k : ℕ, general k
  exact le_antisymm (iSup_le hClosed) (iSup_le hGeneral)
