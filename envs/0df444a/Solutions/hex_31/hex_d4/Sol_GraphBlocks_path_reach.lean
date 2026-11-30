-- Prove2me | solution 1 for GraphBlocks.path_reach
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:56:48.194177+00:00
-- url     : https://prove2.me/submissions/792912c4-ddc7-4bcc-a3cb-5ae3c5c00a25

module
public import Mathlib
public import Definitions.hex_1c.hex_4d.Def_ChoosabilityLib_ErdosRubinTaylor
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
public import Theorems.hex_6e.hex_db.Thm_GraphBlocks_rtg_of_walk
public import Theorems.hex_7c.hex_11.Thm_BrooksTheorem_Aux_mem_nb
public import Theorems.hex_6b.hex_f3.Thm_BrooksTheorem_Aux_restr_adj
public import Theorems.hex_68.hex_f9.Thm_ErdosRubinTaylor_rtg_mem
attribute [local simp] BrooksTheorem.Aux.mem_nb
attribute [local simp] BrooksTheorem.Aux.restr_adj



set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open GraphBlocks
variable {V : Type*} (G : SimpleGraph V)
open ErdosRubinTaylor
variable {G}
namespace GraphBlocks
theorem _root_.solution {U : Set V} (x : V) {a b : V} (p : G.Walk a b) (hp : p.IsPath)
    (hU : ∀ z ∈ p.support, z ≠ x → z ∈ U) :
    ∀ y ∈ p.support, y ≠ x → Relation.ReflTransGen (adjIn G U) y a ∨
      Relation.ReflTransGen (adjIn G U) y b := by
  induction p with
  | nil =>
    intro y hy _
    rw [Walk.support_nil, List.mem_singleton] at hy
    subst hy
    exact Or.inl .refl
  | @cons a c b h p ih =>
    intro y hy hyx
    rw [Walk.cons_isPath_iff] at hp
    have hU' : ∀ z ∈ p.support, z ≠ x → z ∈ U := fun z hz => hU z (by simp [hz])
    rw [Walk.support_cons, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact Or.inl .refl
    · rcases ih hp.1 hU' y hy hyx with h1 | h1
      · by_cases hax : a = x
        · subst hax
          right
          exact rtg_of_walk p (fun z hz => hU' z hz (fun h => hp.2 (h ▸ hz))) y hy
        · left
          have hcU : c ∈ U := rtg_mem h1 (hU' y hy hyx)
          exact h1.tail ⟨hcU, hU a (by simp) hax, h.symm⟩
      · exact Or.inr h1
end GraphBlocks
