-- Prove2me | solution 1 for GreedyUniformity.greedyList_rejected_has_predecessor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:53:10.696376+00:00
-- url     : https://prove2.me/submissions/88c5453d-e3ea-46a3-b607-501804ee9c50

module
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
public import Theorems.hex_d1.hex_ab.Thm_GreedyUniformity_precedes_append_of_mem
public import Theorems.hex_5b.hex_7f.Thm_GreedyUniformity_greedyScan_append
public import Theorems.hex_ce.hex_50.Thm_GreedyUniformity_greedyScan_subset_union
public import Theorems.hex_ff.hex_02.Thm_GreedyUniformity_greedyScan_subset
public import Theorems.hex_f4.hex_d2.Thm_GreedyUniformity_greedyStep_subset


set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
namespace GreedyUniformity
theorem _root_.solution (a b : List V) (w : V)
    (hw : w ∉ greedyList G (a ++ w :: b)) :
    ∃ u ∈ greedyList G (a ++ w :: b),
      G.Adj u w ∧ Precedes (a ++ w :: b) u w := by
  let J : Finset V := greedyScan G ∅ a
  have hscan :
      greedyList G (a ++ w :: b) =
        greedyScan G (greedyStep G J w) b := by
    unfold greedyList
    rw [greedyScan_append]
    rfl
  have hblock : ∃ u ∈ J, G.Adj u w := by
    by_contra h
    have hwstep : w ∈ greedyStep G J w := by
      simp [greedyStep, h]
    have hwfinal : w ∈ greedyList G (a ++ w :: b) := by
      rw [hscan]
      exact greedyScan_subset G (greedyStep G J w) b hwstep
    exact hw hwfinal
  rcases hblock with ⟨u, huJ, hadj⟩
  have huStep : u ∈ greedyStep G J w :=
    greedyStep_subset G J w huJ
  have huFinal : u ∈ greedyList G (a ++ w :: b) := by
    rw [hscan]
    exact greedyScan_subset G (greedyStep G J w) b huStep
  have hua : u ∈ a := by
    have huUnion := greedyScan_subset_union G (∅ : Finset V) a huJ
    simpa [J] using huUnion
  exact ⟨u, huFinal, hadj, precedes_append_of_mem hua (by simp)⟩
end GreedyUniformity
