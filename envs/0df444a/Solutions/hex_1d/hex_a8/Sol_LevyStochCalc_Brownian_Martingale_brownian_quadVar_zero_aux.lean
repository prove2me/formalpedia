-- Prove2me | solution 1 for LevyStochCalc.Brownian.Martingale.brownian_quadVar_zero_aux
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:16:55.162214+00:00
-- url     : https://prove2.me/submissions/e0983d8f-262b-44b4-83e6-ef1090bca499

import Definitions.hex_7c.hex_f9.Def_LevyStochCalc_Brownian_MartingaleQuadVar_F001
import Theorems.hex_e0.hex_10.Thm_LevyStochCalc_Brownian_Martingale_brownianMotion_sq_integrable
import Theorems.hex_a8.hex_08.Thm_LevyStochCalc_Brownian_Martingale_condExp_increment_sq_eq_var_aux

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
namespace LevyStochCalc.Brownian.Martingale
universe u
variable {Ω : Type u} [MeasurableSpace Ω]

theorem _root_.solution {P : Measure Ω} [IsProbabilityMeasure P]
    (W : LevyStochCalc.Brownian.BrownianMotion P)
    {t : ℝ} (ht : 0 ≤ t) :
    P[(fun ω => (W.W t ω)^2 - t) | (naturalFiltration W).seq 0]
      =ᵐ[P] (fun _ => 0 : Ω → ℝ) := by
  have hm := (naturalFiltration W).le' 0
  rcases eq_or_lt_of_le ht with rfl | hpos
  · have h : (fun ω => (W.W 0 ω)^2 - (0 : ℝ)) =ᵐ[P] fun _ => 0 := by
      filter_upwards [W.initial_zero] with ω hω
      simp [hω]
    exact (condExp_congr_ae h).trans
      (EventuallyEq.of_eq (condExp_const hm (0 : ℝ)))
  · have he : (fun ω => (W.W t ω)^2) =ᵐ[P]
        (fun ω => (W.W t ω - W.W 0 ω)^2) := by
      filter_upwards [W.initial_zero] with ω hω
      simp [hω]
    have hc := (condExp_congr_ae (m := (naturalFiltration W).seq 0) he).trans
      (condExp_increment_sq_eq_var_aux W (le_refl 0) hpos)
    have hs := condExp_sub (brownianMotion_sq_integrable W t)
      (integrable_const t) ((naturalFiltration W).seq 0)
    change P[(fun ω => (W.W t ω)^2) - (fun _ => t) |
      (naturalFiltration W).seq 0] =ᵐ[P] _
    filter_upwards [hs, hc] with ω hω hω'
    rw [hω, Pi.sub_apply, hω', condExp_const hm]
    simp
end LevyStochCalc.Brownian.Martingale
