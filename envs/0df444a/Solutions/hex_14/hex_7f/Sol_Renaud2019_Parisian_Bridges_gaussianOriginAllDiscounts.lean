-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.gaussianOriginAllDiscounts
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T01:40:36.214873+00:00
-- url     : https://prove2.me/submissions/9f00237e-3eb0-48ad-9aaf-9d2b58fa708b

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_ca.hex_f5.Thm_Noba2018_Periodic_gaussianExponentAsymptotics
import Theorems.hex_14.hex_d4.Thm_Noba2018_Periodic_Bridges_unboundedActualOrigin
import Theorems.hex_7b.hex_9f.Thm_AvramDividend_Classical_unbounded_scale_zero_origin_zero_discount
import Theorems.hex_a0.hex_1f.Thm_AvramDividend_Classical_chat07_scale_weighted_deriv_integrable_positive_halfline
import Theorems.hex_e4.hex_9f.Thm_Renaud2019_Parisian_Bridges_shiftedWeightedDifferentiable
import Theorems.hex_42.hex_85.Thm_Renaud2019_Parisian_Bridges_normalizedLaplaceDeterminesRightLimit

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (q : ℝ) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W) (hσ : 0 < L.σ)
    (hD : ∀ x > 0, DifferentiableAt ℝ W x)
    (hR : Tendsto (fun x => ((deriv W x : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) (𝓝 (derivZeroPlus W)))
    (hLarge : ∃ t : ℝ, 0 < t ∧ ∀ s ≥ t, q < L.ψ s) :
    W 0 = 0 ∧ derivZeroPlus W = ((2/L.σ^2 : ℝ) : EReal) := by
  have hUV : ¬ L.BoundedVariation := fun h => hσ.ne' h.1
  have hw0 : W 0 = 0 := by
    rcases hq.eq_or_lt with rfl | hq'
    · exact unbounded_scale_zero_origin_zero_discount L W hW hUV
    · exact Noba2018.Periodic.Bridges.unboundedActualOrigin L q hq' W hW hUV
  have hWM : Monotone W := by
    intro x y hxy
    by_cases hx : x < 0
    · rw [hW.1 x hx]
      by_cases hy : y < 0
      · rw [hW.1 y hy]
      · exact hW.2.1 y (le_of_not_gt hy)
    · exact hW.2.2.2.1 (le_of_not_gt hx) ((le_of_not_gt hx).trans hxy) hxy
  obtain ⟨s,hs,hSq⟩ := hLarge
  have hID (t : ℝ) (ht : s ≤ t) :
      IntegrableOn (fun y : ℝ => Real.exp (-t*y)*deriv W y) (Ioi 0) := by
    simpa only [neg_mul] using chat07_scale_weighted_deriv_integrable_positive_halfline
      L q W hW t (hs.le.trans ht) (hSq t ht)
  have hQ : Tendsto (fun x : ℝ => q/x^2) atTop (𝓝 0) := by
    have H := (tendsto_inv_atTop_zero.pow 2).const_mul q
    simpa [div_eq_mul_inv,inv_pow] using H
  have hNorm := (Noba2018.Periodic.gaussianExponentAsymptotics L).1.sub hQ
  have hDq : Tendsto (fun x : ℝ => (L.ψ x-q)/x^2) atTop (𝓝 (L.σ^2/2)) := by
    simpa only [sub_div,sub_zero] using hNorm
  have hInv : Tendsto (fun x : ℝ => ((L.ψ x-q)/x^2)⁻¹) atTop (𝓝 (2/L.σ^2)) := by
    simpa only [inv_div] using hDq.inv₀ (by positivity)
  have hAvg : Tendsto (fun t : ℝ => t*(∫ y in Ioi (0 : ℝ), Real.exp (-t*y)*deriv W y))
      atTop (𝓝 (2/L.σ^2)) := by
    apply hInv.congr'
    filter_upwards [eventually_ge_atTop s] with t ht
    have ht0 : 0 < t := hs.trans_le ht
    have hQt := hSq t ht
    obtain ⟨hI,hLap⟩ := hW.2.2.2.2 t ht0.le hQt
    have hT := (Bridges.shiftedWeightedDifferentiable W t ht0.le hW.2.1
      hW.2.2.2.1 hW.2.2.1 hD (by simpa only [neg_mul] using hI) (hID t ht)
      0 le_rfl).2
    simp only [zero_add,hw0,sub_zero] at hT
    rw [hT, (show (∫ y in Ioi (0 : ℝ), Real.exp (-t*y)*W y) = (L.ψ t-q)⁻¹ from by
      simpa only [neg_mul] using hLap), inv_div, pow_two, div_eq_mul_inv, mul_assoc]
  refine ⟨hw0,?_⟩
  exact Bridges.normalizedLaplaceDeterminesRightLimit atTop id tendsto_id (deriv W)
    s (2/L.σ^2) (derivZeroPlus W) hs (measurable_deriv W)
    (fun x _ => hWM.deriv_nonneg) (hID s le_rfl) hR hAvg
