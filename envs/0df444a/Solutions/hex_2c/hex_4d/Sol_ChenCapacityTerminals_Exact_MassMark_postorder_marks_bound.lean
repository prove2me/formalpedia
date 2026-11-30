-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.MassMark.postorder_marks_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:45:39.941968+00:00
-- url     : https://prove2.me/submissions/506c1b11-ff71-4e06-b6eb-fc7ba32a19ec

import Definitions.hex_3c.hex_40.Def_CCT_MassMark
import Mathlib.Tactic

set_option autoImplicit false

open ChenCapacityTerminals.Exact.MassMark

mutual
theorem cctmm_node (t : ℕ) : ∀ T : MTree,
    (T.mark t).2 * (t + 1) + (T.mark t).1 ≤ T.mass ∧ (T.mark t).1 ≤ t
  | .node b cs => by
    have ih := cctmm_list t cs
    rw [MTree.mark, MTree.mass]
    split_ifs with h
    · constructor
      · simp only [add_zero]; nlinarith
      · simp
    · constructor
      · simp only; nlinarith
      · simp only; omega
theorem cctmm_list (t : ℕ) : ∀ cs : List MTree,
    (MTree.markL t cs).2 * (t + 1) + (MTree.markL t cs).1 ≤ MTree.massL cs
  | [] => by simp [MTree.markL, MTree.massL]
  | c :: cs => by
    have h1 := (cctmm_node t c).1
    have h2 := cctmm_list t cs
    rw [MTree.markL, MTree.massL]
    simp only
    nlinarith
end

theorem solution (t : ℕ) (T : MTree) :
    (T.mark t).1 ≤ t ∧ (T.mark t).2 * (t + 1) + (T.mark t).1 ≤ T.mass :=
  ⟨(cctmm_node t T).2, (cctmm_node t T).1⟩
