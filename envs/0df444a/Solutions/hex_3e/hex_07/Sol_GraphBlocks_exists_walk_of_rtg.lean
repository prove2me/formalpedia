-- Prove2me | solution 1 for GraphBlocks.exists_walk_of_rtg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:56:32.688562+00:00
-- url     : https://prove2.me/submissions/11f24db7-9261-40ad-bb1a-de491bd601ef

module
public import Mathlib
public import Definitions.hex_1c.hex_4d.Def_ChoosabilityLib_ErdosRubinTaylor
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks

set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open GraphBlocks
variable {V : Type*} (G : SimpleGraph V)
open ErdosRubinTaylor
variable {G}
namespace GraphBlocks
theorem _root_.solution {U : Set V} {a b : V} (h : Relation.ReflTransGen (adjIn G U) a b)
    (ha : a ∈ U) : ∃ p : G.Walk a b, ∀ z ∈ p.support, z ∈ U := by
  induction h with
  | refl =>
    exact ⟨.nil, fun z hz => by rw [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ ha⟩
  | tail _ hbc ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨p.concat hbc.2.2, fun z hz => ?_⟩
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
    rcases hz with hz | rfl
    · exact hp z hz
    · exact hbc.2.1
end GraphBlocks
