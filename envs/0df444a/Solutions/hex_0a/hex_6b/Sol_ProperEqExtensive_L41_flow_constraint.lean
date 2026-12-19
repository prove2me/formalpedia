-- Prove2me | solution 1 for ProperEqExtensive.L41.flow_constraint
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:04:34.688137+00:00
-- url     : https://prove2.me/submissions/0cbe373a-9744-4a63-a20e-a97baf44b8b2

import Mathlib

namespace ProperEqExtensive.L41

theorem flow_constraint' {α : Type} [DecidableEq α] (A : Finset α) (astar : α) (ha : astar ∈ A)
    (P εh : ℝ) (k : α → ℕ) :
    ∑ a ∈ A, (if a = astar then P - ∑ a' ∈ A.erase astar, εh ^ k a' else εh ^ k a) = P := by
  rw [← Finset.add_sum_erase A _ ha, if_pos rfl]
  have : ∑ a ∈ A.erase astar, (if a = astar then P - ∑ a' ∈ A.erase astar, εh ^ k a' else εh ^ k a)
      = ∑ a ∈ A.erase astar, εh ^ k a :=
    Finset.sum_congr rfl fun a h => if_neg (Finset.ne_of_mem_erase h)
  rw [this]; ring

end ProperEqExtensive.L41

theorem solution {α : Type} [DecidableEq α] (A : Finset α) (astar : α) (ha : astar ∈ A)
    (P εh : ℝ) (k : α → ℕ) :
    ∑ a ∈ A, (if a = astar then P - ∑ a' ∈ A.erase astar, εh ^ k a' else εh ^ k a) = P :=
  ProperEqExtensive.L41.flow_constraint' A astar ha P εh k
