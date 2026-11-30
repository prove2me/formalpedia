-- Prove2me | Definitions.hex_60.hex_d7.Def_SourceProof_207c996752776124a82ccc00
-- name    : SourceProof_207c996752776124a82ccc00
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:07:30.63355+00:00
-- url     : https://prove2.me/theorems/60d791e5-d396-47bb-8ae5-960c479864ad
-- title:
--   Integral bound for finite sums in extended nonnegative reals
-- statement:
--   Integral bound for finite sums in extended nonnegative reals. The module retains the original source declarations and hypotheses, with the certified source proof where a supporting lemma is required.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/MeanInequalities.lean#L24-L37

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.MeanInequalities


@[expose] public section

open MeasureTheory ENNReal

namespace ENNReal

theorem _root_.Prove2MeSourceProof.h_207c996752776124a82ccc00 {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ}
    {ι : Type*} {f : ι → α → ENNReal} {I : Finset ι}
    (hf : ∀ i ∈ I, AEMeasurable (f i) μ) (hp : 1 ≤ p) :
    (∫⁻ (a : α), (∑ i ∈ I, f i) a ^ p ∂μ) ^ (1 / p) ≤
      ∑ i ∈ I, (∫⁻ (a : α), f i a ^ p ∂μ) ^ (1 / p) := by
  classical
  induction I using Finset.induction with
  | empty => simpa using Or.inl (by bound)
  | insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    refine (ENNReal.lintegral_Lp_add_le (hf i (by simp))
      (I.aemeasurable_sum (fun j hj => hf j (by simp [hj]))) hp).trans ?_
    gcongr
    exact ih (fun j hj => hf j (by simp [hj]))
end ENNReal


