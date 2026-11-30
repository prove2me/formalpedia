-- Prove2me | solution 1 for PvsNP.whole_block_flip_radius
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T19:56:06.142884+00:00
-- url     : https://prove2.me/submissions/d5c09106-b17c-4490-8fc6-613029231a33

import Mathlib

set_option autoImplicit false

theorem solution {Block : Type*} [DecidableEq Block]
    (blocks : Finset Block) (distance : Block → ℕ) (width flips errors : ℕ)
    (valid : ∀ i ∈ blocks, distance i ≤ width)
    (separated : 2 * errors < width) :
    (∃ changed : Finset Block, changed ⊆ blocks ∧ changed.card ≤ flips ∧
      (∑ i ∈ blocks, if i ∈ changed then width - distance i else distance i) ≤ errors) ↔
    (blocks.filter (fun i => width < 2 * distance i)).card ≤ flips ∧
      (∑ i ∈ blocks, min (distance i) (width - distance i)) ≤ errors := by
  let best := blocks.filter (fun i => width < 2 * distance i)
  have bestCost : (∑ i ∈ blocks, if i ∈ best then width - distance i else distance i) =
      ∑ i ∈ blocks, min (distance i) (width - distance i) := by
    apply Finset.sum_congr rfl
    intro i present
    have within := valid i present
    simp only [best, Finset.mem_filter, present, true_and]
    by_cases cheaper : width < 2 * distance i
    · rw [if_pos cheaper, Nat.min_eq_right (by omega)]
    · rw [if_neg cheaper, Nat.min_eq_left (by omega)]
  constructor
  · rintro ⟨changed, included, count, cost⟩
    have chosen : changed = best := by
      ext i
      by_cases present : i ∈ blocks
      · have within := valid i present
        have localCost : (if i ∈ changed then width - distance i else distance i) ≤ errors :=
          (Finset.single_le_sum (f := fun j => if j ∈ changed then width - distance j else distance j)
            (fun _ _ => Nat.zero_le _) present).trans cost
        simp only [best, Finset.mem_filter, present, true_and]
        constructor
        · intro change
          rw [if_pos change] at localCost
          omega
        · intro cheaper
          by_contra absent
          rw [if_neg absent] at localCost
          omega
      · have absent : i ∉ changed := fun mark => present (included mark)
        simp [best, present, absent]
    rw [chosen, bestCost] at cost
    rw [chosen] at count
    exact ⟨count, cost⟩
  · rintro ⟨count, cost⟩
    exact ⟨best, Finset.filter_subset _ _, count, bestCost.trans_le cost⟩

#print axioms solution
