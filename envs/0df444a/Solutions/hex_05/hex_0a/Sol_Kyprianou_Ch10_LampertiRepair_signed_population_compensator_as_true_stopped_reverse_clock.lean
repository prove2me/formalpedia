-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.signed_population_compensator_as_true_stopped_reverse_clock
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T07:19:16.786663+00:00
-- url     : https://prove2.me/submissions/e46bd3af-0761-4526-9a80-0f255a9eb8ac

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Theorems.hex_67.hex_9b.Thm_Kyprianou_Ch10_LampertiRepair_original_population_clock_stops_and_transports_compensator

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

theorem solution
    {Ω : Type*} (Y : Time → Ω → Mass) (w : Ω)
    (clip : ℝ → ℝ≥0) (b : Time) (hclip : Measurable clip)
    (hi : ∀ a z : ℝ, IntervalIntegrable (fun r => (clip r : ℝ)) volume a z)
    (δ : ℝ) (hδ : 0 < δ) (hpos : ∀ r, δ ≤ (clip r : ℝ))
    (hAgree : ∀ r ∈ Ioo (0 : ℝ) (b : ℝ), Y r.toNNReal w = clip r)
    (f : ℝ → ℝ) (hf : Measurable f) (t : Time) (ht : t ≤ b) :
    (∫ r in Ioc 0 (t : ℝ), (Y r.toNNReal w).toReal * f r) =
      ∫ v in Ioc 0 (Clock.occupation Y w t).toReal,
        f ((min (Clock.inverse (Clock.occupation Y w) (ENNReal.ofReal v)) (b : Mass)).toReal) := by
  obtain ⟨inv,hInv,hclock,hCut,hsubst⟩ :=
    Kyprianou.Ch10.LampertiRepair.original_population_clock_stops_and_transports_compensator
      Y w clip b hclip hi δ hδ hpos hAgree
  let c (r : ℝ) := ∫ s in 0..r, (clip s : ℝ)
  let f' (r : ℝ) := f (max (min r (b : ℝ)) 0)
  have hf' : Measurable f' := hf.comp ((measurable_id.min measurable_const).max measurable_const)
  have hct : 0 ≤ c t :=
    intervalIntegral.integral_nonneg NNReal.zero_le_coe (fun _ _ => NNReal.zero_le_coe)
  rw [hclock t ht, ENNReal.toReal_ofReal hct]
  calc
    _ = ∫ r in Ioc 0 (t : ℝ), (Y r.toNNReal w).toReal * f' r := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      have hR : r ≤ (b : ℝ) := hr.2.trans (NNReal.coe_le_coe.mpr ht)
      change (Y r.toNNReal w).toReal * f r = (Y r.toNNReal w).toReal * f' r
      simp only [f',min_eq_left hR,max_eq_left hr.1.le]
    _ = ∫ v in Ioc 0 (c t), f' (inv v) := hsubst f' hf' t ht
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro v hv
      have hvn : 0 ≤ v := hv.1.le
      let u := Real.toNNReal v
      have hu : (u : ℝ) = v := Real.coe_toNNReal _ hvn
      have hu' : (u : Mass) = ENNReal.ofReal v := rfl
      have H := hCut u
      rw [hu, hu'] at H
      change f' (inv v) = f ((min (Clock.inverse (Clock.occupation Y w) (ENNReal.ofReal v)) (b : Mass)).toReal)
      rw [H, ENNReal.toReal_ofReal']
