-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.positiveTimeWindowIntegral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:54:23.018649+00:00
-- url     : https://prove2.me/submissions/76fa32ed-dbfa-4eb5-8087-545af689a7ec

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open MeasureTheory Set Filter
open Kyprianou.Ch08
open scoped NNReal ENNReal
noncomputable section

open scoped Classical in
theorem solution (T : ℝ≥0) (f : ℝ≥0 → ℝ) (hf : Measurable f)
    (hfi : IntegrableOn (fun s : ℝ => f s.toNNReal) (Ioo (0:ℝ) (T:ℝ)))
    (hn : ∀ s, 0 ≤ f s) :
    (∫⁻ s : ℝ≥0, if s<T then ENNReal.ofReal (f s) else 0 ∂positiveTimeLebesgue) =
        ENNReal.ofReal (∫ s in (0:ℝ)..(T:ℝ), f s.toNNReal) := by
  classical
  unfold positiveTimeLebesgue
  have hm : Measurable (fun s : ℝ≥0 => if s<T then ENNReal.ofReal (f s) else 0) :=
    Measurable.ite measurableSet_Iio hf.ennreal_ofReal measurable_const
  rw [lintegral_map hm measurable_real_toNNReal,
    intervalIntegral.integral_of_le T.coe_nonneg,integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall (fun s => hn s.toNNReal))]
  rw [← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr_ae
  filter_upwards [show ∀ᵐ s : ℝ ∂volume, s ≠ 0 from ae_iff.mpr (by simp)] with s hzero
  by_cases hs : 0 ≤ s
  · have hs' : 0 < s := lt_of_le_of_ne hs hzero.symm
    rw [Set.indicator_of_mem (show s ∈ Ici (0:ℝ) from hs)]
    have he : s.toNNReal < T ↔ s < (T:ℝ) := by
      exact NNReal.coe_lt_coe.symm.trans (by rw [Real.coe_toNNReal _ hs])
    by_cases hr : s < (T:ℝ)
    · rw [if_pos (he.mpr hr),Set.indicator_of_mem (show s ∈ Ioo (0:ℝ) (T:ℝ) from ⟨hs',hr⟩)]
    · rw [if_neg (fun h => hr (he.mp h)),Set.indicator_of_notMem
        (show s ∉ Ioo (0:ℝ) (T:ℝ) from fun h => hr h.2)]
  · rw [Set.indicator_of_notMem (show s ∉ Ici (0:ℝ) from hs),
        Set.indicator_of_notMem (show s ∉ Ioo (0:ℝ) (T:ℝ) from fun h => hs h.1.le)]
