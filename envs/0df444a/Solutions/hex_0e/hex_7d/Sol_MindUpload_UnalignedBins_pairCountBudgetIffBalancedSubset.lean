-- Prove2me | solution 1 for MindUpload.UnalignedBins.pairCountBudgetIffBalancedSubset
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-07T21:07:26.721533+00:00
-- url     : https://prove2.me/submissions/6737cd19-ad18-44db-812f-7820be123b2b

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped BigOperators

theorem solution
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lo hi : ι → ℤ) (total imbalance cap : ℤ)
    (_hlo : ∀ i, 0 ≤ lo i) (_hhi : ∀ i, lo i ≤ hi i)
    (ht : total = ∑ i, (hi i + lo i))
    (hw : imbalance = ∑ i, (hi i - lo i)) :
    (∃ s : Finset ι, ∃ a b : ℤ,
      a = ∑ i, (if i ∈ s then hi i else lo i) ∧
      b = ∑ i, (if i ∈ s then lo i else hi i) ∧
      a * (a - 1) + b * (b - 1) ≤ 2 * cap) ↔
    (∃ s : Finset ι,
      (2 * (∑ i ∈ s, (hi i - lo i)) - imbalance)^2
        ≤ 4 * cap + 2 * total - total^2) := by
  have hA : ∀ s : Finset ι, ∑ i, (if i ∈ s then hi i else lo i) =
      ∑ i, lo i + ∑ i ∈ s, (hi i - lo i) := by
    intro s
    have : ∀ i, (if i ∈ s then hi i else lo i) = lo i + (if i ∈ s then hi i - lo i else 0) := by
      intro i; split_ifs <;> ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
  have hB : ∀ s : Finset ι, ∑ i, (if i ∈ s then lo i else hi i) =
      ∑ i, hi i - ∑ i ∈ s, (hi i - lo i) := by
    intro s
    have : ∀ i, (if i ∈ s then lo i else hi i) = hi i - (if i ∈ s then hi i - lo i else 0) := by
      intro i; split_ifs <;> ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter]
  have hT : total = ∑ i, hi i + ∑ i, lo i := by rw [ht, Finset.sum_add_distrib]
  have hI : imbalance = ∑ i, hi i - ∑ i, lo i := by rw [hw, Finset.sum_sub_distrib]
  constructor
  · rintro ⟨s, a, b, ha, hb, h⟩
    refine ⟨s, ?_⟩
    rw [hA] at ha; rw [hB] at hb
    have e : 2 * (a * (a - 1) + b * (b - 1)) - 4 * cap =
        (2 * (∑ i ∈ s, (hi i - lo i)) - imbalance)^2 - (4 * cap + 2 * total - total^2) := by
      rw [ha, hb, hT, hI]; ring
    linarith
  · rintro ⟨s, h⟩
    refine ⟨s, _, _, rfl, rfl, ?_⟩
    have e : 2 * ((∑ i, (if i ∈ s then hi i else lo i)) * ((∑ i, (if i ∈ s then hi i else lo i)) - 1) +
        (∑ i, (if i ∈ s then lo i else hi i)) * ((∑ i, (if i ∈ s then lo i else hi i)) - 1)) - 4 * cap =
        (2 * (∑ i ∈ s, (hi i - lo i)) - imbalance)^2 - (4 * cap + 2 * total - total^2) := by
      rw [hA, hB, hT, hI]; ring
    linarith
