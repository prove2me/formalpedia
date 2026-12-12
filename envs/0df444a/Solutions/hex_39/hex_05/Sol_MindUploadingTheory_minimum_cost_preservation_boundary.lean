-- Prove2me | solution 1 for MindUploadingTheory.minimum_cost_preservation_boundary
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T21:14:31.970852+00:00
-- url     : https://prove2.me/submissions/6bd03ba9-846f-4b6b-a276-bbdb85eccbff

import Definitions.hex_c2.hex_37.Def_MUT_PreservationBoundary
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.ConditionallyCompleteLattice.Finset
open MindUploadingTheory

theorem solution
    {B Q W O A : Type} [Fintype B] [Fintype Q] [Nonempty Q]
    [Fintype W] [Fintype O] [Fintype A] [Nonempty A] [DecidableEq O]
    (m : MUTBoundaryModel B Q W O A) (ε : ℝ)
    (hp : ∀ q, IsFiniteLaw (m.mass q))
    (hl : ∀ q w a, 0 ≤ m.loss q w a)
    (hc : ∀ b, 0 ≤ m.cost b) :
    ((∃ b, ∀ q, mutBoundaryCellRisk m b q ≤ ε) ↔
      ∃ b, ∃ d : Q → O → A,
        mutBoundaryOptimal m ε b ∧
        (∀ q, mutBoundaryExpected m b q (d q) = mutBoundaryCellRisk m b q) ∧
        (∀ q, mutBoundaryExpected m b q (d q) ≤ ε)) ∧
    (∀ b, mutBoundaryRisk m b ≤ ε ↔ ∀ q, mutBoundaryCellRisk m b q ≤ ε) := by
  classical
  have L1 : ∀ b q (d : O → A), mutBoundaryExpected m b q d = ∑ o, mutBoundaryCell m b q o (d o) := by
    intro b q d
    unfold mutBoundaryExpected mutBoundaryCell
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    simp
  have L2 : ∀ b q o, ∃ a, mutBoundaryCell m b q o a = sInf (Set.range (mutBoundaryCell m b q o)) ∧
      ∀ a', sInf (Set.range (mutBoundaryCell m b q o)) ≤ mutBoundaryCell m b q o a' := by
    intro b q o
    obtain ⟨a, -, ha⟩ := Finset.exists_min_image Finset.univ (mutBoundaryCell m b q o) Finset.univ_nonempty
    have bdd : BddBelow (Set.range (mutBoundaryCell m b q o)) := (Set.finite_range _).bddBelow
    refine ⟨a, le_antisymm (le_csInf (Set.range_nonempty _) ?_) (csInf_le bdd ⟨a, rfl⟩), fun a' => csInf_le bdd ⟨a', rfl⟩⟩
    rintro _ ⟨a', rfl⟩; exact ha a' (Finset.mem_univ _)
  choose dstar hd1 hd2 using L2
  have Ed : ∀ b q, mutBoundaryExpected m b q (dstar b q) = mutBoundaryCellRisk m b q := by
    intro b q; rw [L1]; unfold mutBoundaryCellRisk
    exact Finset.sum_congr rfl (fun o _ => hd1 b q o)
  have Ege : ∀ b q d, mutBoundaryCellRisk m b q ≤ mutBoundaryExpected m b q d := by
    intro b q d; rw [L1]; unfold mutBoundaryCellRisk
    exact Finset.sum_le_sum (fun o _ => hd2 b q o (d o))
  have L3 : ∀ b q, mutBoundaryBayes m b q = mutBoundaryCellRisk m b q := by
    intro b q
    unfold mutBoundaryBayes
    apply le_antisymm
    · rw [← Ed b q]
      exact csInf_le ⟨mutBoundaryCellRisk m b q, by rintro _ ⟨d, rfl⟩; exact Ege b q d⟩ ⟨_, rfl⟩
    · apply le_csInf (Set.range_nonempty _)
      rintro _ ⟨d, rfl⟩; exact Ege b q d
  have P2 : ∀ b, mutBoundaryRisk m b ≤ ε ↔ ∀ q, mutBoundaryCellRisk m b q ≤ ε := by
    intro b
    unfold mutBoundaryRisk
    rw [csSup_le_iff (Set.finite_range _).bddAbove (Set.range_nonempty _)]
    constructor
    · intro h q; rw [← L3]; exact h _ ⟨q, rfl⟩
    · rintro h _ ⟨q, rfl⟩; rw [L3]; exact h q
  refine ⟨⟨?_, ?_⟩, P2⟩
  · rintro ⟨b0, hb0⟩
    obtain ⟨b, hbmem, hbmin⟩ := Finset.exists_min_image
      (Finset.univ.filter (fun b => ∀ q, mutBoundaryCellRisk m b q ≤ ε)) m.cost
      ⟨b0, by simp [hb0]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hbmem hbmin
    refine ⟨b, dstar b, ⟨(P2 b).2 hbmem, fun c hc => hbmin c ((P2 c).1 hc)⟩, Ed b, fun q => (Ed b q).trans_le (hbmem q)⟩
  · rintro ⟨b, d, hopt, -, -⟩
    exact ⟨b, (P2 b).1 hopt.1⟩


