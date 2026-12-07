-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.bounded_compensator_and_martingale_limit_give_exponential_limit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T13:25:15.154497+00:00
-- url     : https://prove2.me/submissions/8c5a537f-87c5-42fa-8442-8f01ee6a2a07

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence

open MeasureTheory Set Filter
open scoped NNReal Topology
set_option autoImplicit false

theorem solution (L : ℝ≥0 → ℝ) (ψ C m : ℝ) (hL : ∀ t, 0 ≤ L t)
    (h : ∀ t : ℝ≥0,
      IntegrableOn (fun r : ℝ => L (Real.toNNReal r)) (Ioc (0 : ℝ) (t : ℝ)) ∧
        (∫ r in Ioc (0 : ℝ) (t : ℝ), L (Real.toNNReal r)) ≤ C)
    (hM : Tendsto (fun t : ℝ≥0 => L t - ψ *
      (∫ r in Ioc (0 : ℝ) (t : ℝ), L (Real.toNNReal r))) atTop (𝓝 m)) :
    ∃ l : ℝ, Tendsto L atTop (𝓝 l) := by
  let A (t : ℝ≥0) := ∫ r in Ioc (0 : ℝ) (t : ℝ), L (Real.toNNReal r)
  have hA : Monotone A := by
    intro a b hab
    exact setIntegral_mono_set (h b).1 (Eventually.of_forall fun r => hL (Real.toNNReal r))
      (Filter.Eventually.of_forall fun _ hmem => Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hab) hmem)
  have hB : BddAbove (range A) := ⟨C, fun _ ⟨t, ht⟩ => ht ▸ (h t).2⟩
  have hLim := tendsto_atTop_ciSup hA hB
  refine ⟨m + ψ * iSup A, ?_⟩
  have hSum := hM.add (hLim.const_mul ψ)
  convert hSum using 1
  funext t
  change L t = (L t - ψ * A t) + ψ * A t
  ring
