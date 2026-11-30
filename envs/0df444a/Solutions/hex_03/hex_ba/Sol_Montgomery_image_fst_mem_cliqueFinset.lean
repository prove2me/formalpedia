-- Prove2me | solution 1 for Montgomery.image_fst_mem_cliqueFinset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:49:56.009987+00:00
-- url     : https://prove2.me/submissions/891824f6-c118-40b5-9a17-540efbcdb579

module
public import Definitions.hex_90.hex_63.Def_Montgomery_Main
public import Definitions.hex_1a.hex_48.Def_Montgomery_BlowUp

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace Montgomery
theorem _root_.solution {T : Finset (V × Fin r)}
    (hT : T ∈ (blowUp G r).cliqueFinset r) : T.image Prod.fst ∈ G.cliqueFinset r := by
  rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff] at hT ⊢
  obtain ⟨hTc, hTr⟩ := hT
  have hinj : Set.InjOn Prod.fst (T : Set (V × Fin r)) := by
    intro a ha b hb hab
    by_contra hne
    have := (hTc ha hb hne).2
    rw [hab] at this
    exact G.irrefl this
  refine ⟨?_, by rw [card_image_of_injOn hinj, hTr]⟩
  intro x hx y hy hxy
  simp only [coe_image, Set.mem_image, mem_coe] at hx hy
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact (hTc ha hb fun h => hxy (h ▸ rfl)).2
end Montgomery
