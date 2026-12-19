-- Prove2me | solution 1 for CVQKD.Parallel.Reconciliation.randomizedSelectionKernel_total_weight
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:41.968799+00:00
-- url     : https://prove2.me/submissions/a80be766-5935-4cce-98ca-abd3191ea358

import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_bf.hex_77.Def_CVQKD_Parallel_Reconciliation_PrehashSeeded

noncomputable section

/-! A concrete finite classical transition: first sample an independent seed,
then apply a fixed measurable deterministic output and acceptance rule. The
resulting family retains the seed in its public index. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
open MeasureTheory
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Reconciliation
variable {X J F : Type*} [MeasurableSpace X] [Fintype J] [Fintype F]
  [MeasurableSpace J] [MeasurableSingletonClass J]

theorem solution
    (p : F → ℝ) (hp : ∀ f, 0 ≤ p f) (hp1 : ∑ f, p f = 1)
    (out : F → X → J) (hout : ∀ f, Measurable (out f))
    (A : F → Set X) (hA : ∀ f, MeasurableSet (A f)) (x : X) :
    (∑ j, (randomizedSelectionKernel p hp hp1 out hout A hA).weight j x) =
      ∑ f, if x ∈ A f then p f else 0 := by
  change (∑ j, ∑ f, if x ∈ A f ∧ out f x = j then p f else 0) = _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  by_cases hx : x ∈ A f <;> simp [hx]
