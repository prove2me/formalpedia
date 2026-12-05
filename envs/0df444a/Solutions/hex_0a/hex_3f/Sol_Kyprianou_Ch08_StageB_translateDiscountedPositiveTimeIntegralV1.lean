-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.translateDiscountedPositiveTimeIntegralV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:30:31.385996+00:00
-- url     : https://prove2.me/submissions/2397e29a-fa09-4fdf-b601-30f692125107

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter Topology Kyprianou.Ch08
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (q : ℝ) (r : ℝ≥0) (f : ℝ≥0 → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ t : ℝ≥0, if r ≤ t then ENNReal.ofReal (Real.exp (-q * (t : ℝ))) *
        f (t-r) else 0 ∂positiveTimeLebesgue) =
      ENNReal.ofReal (Real.exp (-q * (r : ℝ))) *
        (∫⁻ s : ℝ≥0, ENNReal.ofReal (Real.exp (-q * (s : ℝ))) * f s ∂positiveTimeLebesgue) := by
  let w (t : ℝ≥0) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-q * (t : ℝ)))
  have hw : Measurable w := (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_coe_nnreal_real)).ennreal_ofReal
  have hMe : Measurable (fun t : ℝ≥0 => if r ≤ t then w t * f (t-r) else 0) :=
    Measurable.ite measurableSet_Ici
      (hw.mul (hf.comp (continuous_id.sub continuous_const).measurable)) measurable_const
  have hwt : Measurable (fun t : ℝ≥0 => w t * f t) := hw.mul hf
  change (∫⁻ t, if r ≤ t then w t * f (t-r) else 0 ∂positiveTimeLebesgue) =
    w r * ∫⁻ t, w t * f t ∂positiveTimeLebesgue
  rw [positiveTimeLebesgue, lintegral_map hMe measurable_real_toNNReal,
    lintegral_map hwt measurable_real_toNNReal]
  let G (u : ℝ) : ℝ≥0∞ := if (r : ℝ) ≤ u then
    ENNReal.ofReal (Real.exp (-q*u)) * f ((u-(r : ℝ)).toNNReal) else 0
  have hGL :
      (∫⁻ u : ℝ in Ici (0 : ℝ), if r ≤ u.toNNReal then w u.toNNReal *
        f (u.toNNReal-r) else 0) = ∫⁻ u : ℝ, G u := by
    rw [← lintegral_indicator measurableSet_Ici]
    apply lintegral_congr
    intro u
    dsimp only [G]
    by_cases hu : 0 ≤ u
    · rw [indicator_of_mem (mem_Ici.mpr hu)]
      have hc : (u.toNNReal : ℝ) = u := Real.coe_toNNReal u hu
      have hop : u.toNNReal-r = (u-(r : ℝ)).toNNReal := by rw [NNReal.sub_def, hc]
      by_cases hr : r ≤ u.toNNReal
      · rw [if_pos hr, hop, if_pos (by exact (NNReal.coe_le_coe.mpr hr).trans_eq hc)]
        simp only [w, hc]
      · rw [if_neg hr, if_neg (fun h => hr (NNReal.coe_le_coe.mp (h.trans_eq hc.symm)))]
    · rw [indicator_of_notMem (show u ∉ Ici (0 : ℝ) from hu),
        if_neg (fun hr => hu (r.coe_nonneg.trans hr))]
  rw [hGL, ← lintegral_add_left_eq_self G (r : ℝ)]
  have hForm (u : ℝ) : G ((r : ℝ) + u) =
      w r * (Ici (0 : ℝ)).indicator (fun s => w s.toNNReal * f s.toNNReal) u := by
    dsimp only [G]
    by_cases hu : 0 ≤ u
    · rw [if_pos (le_add_of_nonneg_right hu), indicator_of_mem (mem_Ici.mpr hu)]
      have h1 : -(q : ℝ)*((r : ℝ)+u) = -q*(r : ℝ) + -q*u := by ring
      rw [h1, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
      simp only [w, Real.coe_toNNReal u hu, add_sub_cancel_left, mul_assoc]
    · rw [if_neg (fun h => hu (le_of_add_le_add_left (show (r : ℝ)+0 ≤ (r : ℝ)+u by simpa using h))),
        indicator_of_notMem (show u ∉ Ici (0 : ℝ) from hu), mul_zero]
  simp_rw [hForm]
  rw [lintegral_const_mul, lintegral_indicator measurableSet_Ici]
  exact (hwt.comp measurable_real_toNNReal).indicator measurableSet_Ici
