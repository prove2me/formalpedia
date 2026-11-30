-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_band_atomic_integrand_pointwise
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:06:34.253038+00:00
-- url     : https://prove2.me/submissions/086f3ff9-3c3d-4de0-aafa-5ecbb6cc9b3f

import Mathlib
import Theorems.hex_a3.hex_a9.Thm_AvramDividend_Classical_avram_p4_d_dividend_original_paymentTimes_measurableSet
import Theorems.hex_b5.hex_d9.Thm_AvramDividend_Classical_avram_locmoll_band_zero_drop_measurable
import Theorems.hex_92.hex_98.Thm_AvramDividend_Classical_avram_p4_d_dividend_original_stopped_true_atom_discounted_cash_summable
import Theorems.hex_4f.hex_22.Thm_AvramDividend_Classical_dividendMeasure_singleton_eq_rightLimit_sub
import Theorems.hex_95.hex_3f.Thm_AvramDividend_Classical_dividendStrategy_le_rightLimit
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (x q : ℝ)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) (H : ℝ≥0)
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g) :
    let S : Set ℝ := paymentTimes (ruinTime X x D ω) ∩ Iic (H : ℝ)
    let U : Set ℝ := {t : ℝ | rightLimit D t.toNNReal ω = D t.toNNReal ω}
    let μ := (dividendMeasure D ω).restrict S
    let Q : ℝ → ℝ → ℝ := fun a b => if a = b then deriv g a else (g a - g b) / (a - b)
    let F : ℝ → ℝ := fun t => Real.exp (-(q * t)) *
      (1 - Q (riskProcess X x D t.toNNReal ω)
        (x + X.X t.toNNReal ω - rightLimit D t.toNNReal ω))
    (∀ s : ℝ≥0, F (s : ℝ) * (rightLimit D s ω - D s ω) =
      Real.exp (-(q * (s : ℝ))) *
        ((rightLimit D s ω - D s ω) + g (x + X.X s ω - rightLimit D s ω) -
          g (riskProcess X x D s ω))) →
    ∀ s : ℝ≥0, (S ∩ Uᶜ).indicator (fun t : ℝ => μ.real {t} • F t) (s : ℝ) = if s ≤ H ∧ (s = 0 ∨ (s : ℝ≥0∞) < ruinTime X x D ω) then
        Real.exp (-(q * (s : ℝ))) *
          ((rightLimit D s ω - D s ω) + g (x + X.X s ω - rightLimit D s ω) -
            g (riskProcess X x D s ω))
      else 0 := by 
  classical
  dsimp only
  intro hprod s
  let S : Set ℝ := paymentTimes (ruinTime X x D ω) ∩ Iic (H : ℝ)
  let U : Set ℝ := {t : ℝ | rightLimit D t.toNNReal ω = D t.toNNReal ω}
  let μ := (dividendMeasure D ω).restrict S
  let F : ℝ → ℝ := fun t => Real.exp (-(q * t)) *
    (1 - (if riskProcess X x D t.toNNReal ω = x + X.X t.toNNReal ω - rightLimit D t.toNNReal ω
      then deriv g (riskProcess X x D t.toNNReal ω) else
      (g (riskProcess X x D t.toNNReal ω) - g (x + X.X t.toNNReal ω - rightLimit D t.toNNReal ω)) /
      (riskProcess X x D t.toNNReal ω - (x + X.X t.toNNReal ω - rightLimit D t.toNNReal ω))))
  change ∀ s : ℝ≥0, F (s : ℝ) * _ = _ at hprod
  let A := S ∩ Uᶜ
  let f : ℝ → ℝ := fun t => A.indicator (fun t => μ.real {t} • F t) t
  have hmass : ∀ t ∈ S, μ {t} = ENNReal.ofReal (rightLimit D t.toNNReal ω - D t.toNNReal ω) := by
    intro t ht
    rw [Measure.restrict_apply (measurableSet_singleton _), Set.singleton_inter_of_mem ht]
    have hh := dividendMeasure_singleton_eq_rightLimit_sub D hD ω t.toNNReal
    rwa [Real.coe_toNNReal _ ht.1.1] at hh
  change f (s : ℝ) = _
  have hmem : (s : ℝ) ∈ S ↔ s ≤ H ∧ (s = 0 ∨ (s : ℝ≥0∞) < ruinTime X x D ω) := by
    simp [S, paymentTimes, ENNReal.ofReal_coe_nnreal, and_comm, s.2]
  by_cases he : (s : ℝ) ∈ S
  · rw [if_pos (hmem.mp he)]
    by_cases hu : (s : ℝ) ∈ U
    · have hd : rightLimit D s ω = D s ω := by simpa [U] using hu
      rw [show f (s : ℝ) = 0 from indicator_of_notMem (fun ht => ht.2 hu) _]
      rw [← hprod s, hd, sub_self, mul_zero]
    · rw [show f (s : ℝ) = μ.real {(s : ℝ)} • F (s : ℝ) from indicator_of_mem (show (s : ℝ) ∈ A from ⟨he, hu⟩) _]
      rw [measureReal_def, hmass _ he, Real.toNNReal_coe, ENNReal.toReal_ofReal (sub_nonneg.mpr (dividendStrategy_le_rightLimit D hD ω s)), smul_eq_mul, mul_comm]
      exact hprod s
  · rw [if_neg (fun h => he (hmem.mpr h))]
    exact indicator_of_notMem (fun h => he h.1) _
