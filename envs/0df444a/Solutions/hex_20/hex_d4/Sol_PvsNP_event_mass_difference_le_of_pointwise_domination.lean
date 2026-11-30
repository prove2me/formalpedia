-- Prove2me | solution 1 for PvsNP.event_mass_difference_le_of_pointwise_domination
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T23:45:47.771872+00:00
-- url     : https://prove2.me/submissions/d6d73a00-ce91-4f9c-88f0-7d265d670db7

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false

theorem solution {Outcome : Type*}
    [DecidableEq Outcome] (outcomes event : Finset Outcome) (inside : event ⊆ outcomes)
    (base observed : Outcome → ℝ) (loss : ℝ) (lossNonneg : 0 ≤ loss)
    (baseNonneg : ∀ i ∈ outcomes, 0 ≤ base i)
    (baseTotal : ∑ i ∈ outcomes, base i = 1)
    (observedTotal : ∑ i ∈ outcomes, observed i = 1)
    (lower : ∀ i ∈ outcomes, (1 - loss) * base i ≤ observed i) :
    |(∑ i ∈ event, observed i) - ∑ i ∈ event, base i| ≤ loss := by
  have defect (part : Finset Outcome) (partInside : part ⊆ outcomes) :
      (∑ i ∈ part, base i) - ∑ i ∈ part, observed i ≤ loss := by
    have basePartLE : (∑ i ∈ part, base i) ≤ 1 := by
      rw [← baseTotal]
      exact Finset.sum_le_sum_of_subset_of_nonneg partInside (fun i member _ => baseNonneg i member)
    have eventLower : (1 - loss) * (∑ i ∈ part, base i) ≤ ∑ i ∈ part, observed i := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun i member => lower i (partInside member))
    have lossPartLE := mul_le_mul_of_nonneg_left basePartLE lossNonneg
    rw [sub_mul, one_mul] at eventLower
    rw [mul_one] at lossPartLE
    linarith only [eventLower, lossPartLE]
  have complement := defect (outcomes \ event) Finset.sdiff_subset
  have baseSplit := Finset.sum_sdiff (f := base) inside
  have observedSplit := Finset.sum_sdiff (f := observed) inside
  rw [baseTotal] at baseSplit
  rw [observedTotal] at observedSplit
  exact abs_le.mpr ⟨by linarith only [defect event inside],
    by linarith only [complement, baseSplit, observedSplit]⟩
