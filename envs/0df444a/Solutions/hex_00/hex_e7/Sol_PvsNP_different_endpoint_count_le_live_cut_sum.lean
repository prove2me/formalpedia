-- Prove2me | solution 1 for PvsNP.different_endpoint_count_le_live_cut_sum
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-02T18:26:45.507757+00:00
-- url     : https://prove2.me/submissions/100ab9ee-6e89-4460-9046-e0091cebc60a

import Mathlib

set_option autoImplicit false

namespace Submission

theorem exists_color_change {Color : Type} (color : ℕ → Color) {s f : ℕ}
    (ordered : s ≤ f) (differs : color s ≠ color f) :
    ∃ k, s ≤ k ∧ k < f ∧ color k ≠ color (k + 1) := by
  induction f with
  | zero =>
    have eq : s = 0 := Nat.eq_zero_of_le_zero ordered
    exact (differs (congrArg color eq)).elim
  | succ f ih =>
    have strict : s < f + 1 := lt_of_le_of_ne ordered
      (fun eq => differs (congrArg color eq))
    have early : s ≤ f := Nat.lt_succ_iff.mp strict
    by_cases last : color f = color (f + 1)
    · obtain ⟨k, left, right, change⟩ := ih early
        (fun eq => differs (eq.trans last))
      exact ⟨k, left, Nat.lt_succ_of_lt right, change⟩
    · exact ⟨f, early, Nat.lt_succ_self f, last⟩

/-- A chronological wire with endpoints of different colors is live at
some cut where the color changes. Summing the live counts over those
cuts bounds all differently colored wires, even when lifetimes overlap. -/
theorem different_endpoint_count_le_live_cut_sum {Edge Color : Type}
    [DecidableEq Edge] [DecidableEq Color]
    (edges : Finset Edge) (start finish : Edge → ℕ) (color : ℕ → Color) (horizon : ℕ)
    (ordered : ∀ e ∈ edges, start e ≤ finish e)
    (bounded : ∀ e ∈ edges, finish e ≤ horizon) :
    (edges.filter (fun e => color (start e) ≠ color (finish e))).card ≤
      ∑ k ∈ (Finset.range horizon).filter (fun k => color k ≠ color (k + 1)),
        (edges.filter (fun e => start e ≤ k ∧ k < finish e)).card := by
  let cuts := (Finset.range horizon).filter (fun k => color k ≠ color (k + 1))
  let live (k : ℕ) := edges.filter (fun e => start e ≤ k ∧ k < finish e)
  refine (Finset.card_le_card (t := cuts.biUnion live) ?_).trans Finset.card_biUnion_le
  intro e mem
  obtain ⟨inEdges, differs⟩ := Finset.mem_filter.mp mem
  obtain ⟨k, left, right, change⟩ := exists_color_change color (ordered e inEdges) differs
  exact Finset.mem_biUnion.mpr
    ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (right.trans_le (bounded e inEdges)), change⟩,
      Finset.mem_filter.mpr ⟨inEdges, left, right⟩⟩

end Submission

theorem solution {Edge Color : Type}
    [DecidableEq Edge] [DecidableEq Color]
    (edges : Finset Edge) (start finish : Edge → ℕ) (color : ℕ → Color) (horizon : ℕ)
    (ordered : ∀ e ∈ edges, start e ≤ finish e)
    (bounded : ∀ e ∈ edges, finish e ≤ horizon) :
    (edges.filter (fun e => color (start e) ≠ color (finish e))).card ≤
      ∑ k ∈ (Finset.range horizon).filter (fun k => color k ≠ color (k + 1)),
        (edges.filter (fun e => start e ≤ k ∧ k < finish e)).card := by
  exact Submission.different_endpoint_count_le_live_cut_sum edges start finish color horizon ordered bounded

#print axioms solution
