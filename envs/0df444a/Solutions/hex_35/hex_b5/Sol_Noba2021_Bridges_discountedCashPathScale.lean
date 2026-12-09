-- Prove2me | solution 1 for Noba2021.Bridges.discountedCashPathScale
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:19:39.453993+00:00
-- url     : https://prove2.me/submissions/b49355cc-d39b-48e6-b01c-e5f2b0e51636

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_b3.hex_8b.Thm_Noba2021_Bridges_cashCumulativeLaplace
import Mathlib
open MeasureTheory Set Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (A : ℝ≥0 → ℝ)
    (hA : Monotone A) (h0 : 0 ≤ A 0)
    (hC : ∀ t, ContinuousWithinAt A (Ici t) t)
    (q α : ℝ) (hq : 0 < q) (hα : 0 ≤ α) :
    discountedIntegral q (fun t => α*A t) =
      ENNReal.ofReal α * discountedIntegral q A := by
  let w (s : ℝ) := ENNReal.ofReal (q*Real.exp (-q*s))
  let p (s : ℝ) := ENNReal.ofReal (A s.toNNReal)
  have he := Noba2021.Bridges.cashCumulativeLaplace (fun t => α*A t)
    (fun s t hst => mul_le_mul_of_nonneg_left (hA hst) hα) (mul_nonneg hα h0)
    (fun t => (hC t).const_mul α) q hq
  have H := Noba2021.Bridges.cashCumulativeLaplace A hA h0 hC q hq
  rw [he,H]
  change (∫⁻ s in Ici (0:ℝ), w s*ENNReal.ofReal (α*A s.toNNReal)) =
    ENNReal.ofReal α*(∫⁻ s in Ici (0:ℝ), w s*p s)
  have hw : Measurable w := by unfold w; fun_prop
  have hp : Measurable p := (hA.measurable.comp measurable_real_toNNReal).ennreal_ofReal
  have hm : Measurable (fun s : ℝ => w s*p s) := hw.mul hp
  rw [← lintegral_const_mul _ hm]
  apply lintegral_congr_ae
  refine Filter.Eventually.of_forall (fun s => ?_)
  change w s*ENNReal.ofReal (α*A s.toNNReal) = ENNReal.ofReal α*(w s*p s)
  rw [ENNReal.ofReal_mul hα]
  change w s*(ENNReal.ofReal α*p s) = ENNReal.ofReal α*(w s*p s)
  ac_rfl
