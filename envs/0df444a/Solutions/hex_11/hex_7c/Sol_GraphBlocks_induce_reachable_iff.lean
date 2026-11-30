-- Prove2me | solution 1 for GraphBlocks.induce_reachable_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:56:14.812311+00:00
-- url     : https://prove2.me/submissions/0b300db2-3a17-437a-8cb3-eb9f941f3a90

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
theorem _root_.solution {T : Set V} (x y : T) :
    (G.induce T).Reachable x y ↔ Relation.ReflTransGen (adjIn G T) x.1 y.1 := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact .refl
    | cons h _ ih => exact .head ⟨Subtype.prop _, Subtype.prop _, h⟩ ih
  · intro h
    obtain ⟨x, hx⟩ := x
    obtain ⟨y, hy⟩ := y
    have key : ∀ a b, Relation.ReflTransGen (adjIn G T) a b → ∀ (ha : a ∈ T) (hb : b ∈ T),
        (G.induce T).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b hab
      induction hab with
      | refl => intro _ _; exact Reachable.refl _
      | tail _ hbc ih =>
        intro ha _
        exact (ih ha hbc.1).trans (Adj.reachable hbc.2.2)
    exact key x y h hx hy
end GraphBlocks
