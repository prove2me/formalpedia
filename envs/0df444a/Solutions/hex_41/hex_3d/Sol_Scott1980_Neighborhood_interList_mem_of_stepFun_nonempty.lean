-- Prove2me | solution 1 for Scott1980.Neighborhood.interList_mem_of_stepFun_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:18:39.670716+00:00
-- url     : https://prove2.me/submissions/acef7cf7-232b-433a-bf8d-1974b0422bf2

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Theorems.hex_64.hex_f5.Thm_Scott1980_Neighborhood_rel_interList_of_selection

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
namespace Scott1980.Neighborhood
theorem _root_.solution {L : List (Set α × Set β)}
    (h : (stepFun L : Set (ApproximableMap V₀ V₁)).Nonempty) {sub : List (Set α × Set β)}
    (hsub : sub.Sublist L) {Z : Set α} (hZ : V₀.mem Z) (hZle : ∀ p ∈ sub, Z ⊆ p.1) :
    V₁.mem (interList V₁.master (sub.map Prod.snd)) := by
  obtain ⟨f, hf⟩ := h
  have hmem : ∀ p ∈ sub, f.rel p.1 p.2 := fun p hp => hf p (hsub.subset hp)
  exact f.rel_cod (rel_interList_of_selection hZ hmem hZle)
end Scott1980.Neighborhood
