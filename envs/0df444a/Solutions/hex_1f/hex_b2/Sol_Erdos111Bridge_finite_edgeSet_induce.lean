-- Prove2me | solution 1 for Erdos111Bridge.finite_edgeSet_induce
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:01:50.292741+00:00
-- url     : https://prove2.me/submissions/429627ba-e4f2-4c1b-bc34-f28a5c02bab0

import Mathlib
import Definitions.hex_f8.hex_44.Def_E111_Bridge

universe u 

open Filter Cardinal SimpleGraph Set
open scoped Cardinal
open Plasma FC
variable {V : Type*} {G : SimpleGraph V}
theorem solution (S : Set V) (hS : S.Finite) :
    ((⊤ : G.Subgraph).induce S).edgeSet.Finite := by
  have : Finite S := hS.to_subtype
  refine (Set.finite_range (Sym2.map (Subtype.val : S → V))).subset ?_
  intro e he
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : ((⊤ : G.Subgraph).induce S).Adj x y := he
    exact ⟨s(⟨x, hxy.1⟩, ⟨y, hxy.2.1⟩), rfl⟩
