-- Prove2me | solution 1 for LeanPool.K5MinorFreeChoosability.card_neighbor_le_card_sameCycle
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:09:05.982754+00:00
-- url     : https://prove2.me/submissions/7d94c7a0-24c4-4e51-9256-630a81b17518

module
public import Definitions.hex_f5.hex_59.Def_LeanPool_K5MinorFreeChoosability_Planar_MinorClosed
public import Definitions.hex_6b.hex_a7.Def_LeanPool_K5MinorFreeChoosability_Planar_Nonplanar

set_option autoImplicit true
@[expose] public section
public section
open LeanPool LeanPool.K5MinorFreeChoosability
open Equiv Equiv.Perm
variable {V : Type*} {G : SimpleGraph V}
namespace LeanPool.K5MinorFreeChoosability
theorem _root_.solution [Finite V] {σ : Perm G.Dart}
    (hσ : IsRotationSystem G σ) (d : G.Dart) :
    Nat.card {u // G.Adj d.fst u} ≤ Nat.card {e // SameCycle σ d e} := by
  classical
  have := Fintype.ofFinite V
  refine Nat.card_le_card_of_injective (fun u => ⟨⟨(d.fst, u.1), u.2⟩,
    hσ.sameCycle d _ rfl⟩) fun u u' h => ?_
  have := congrArg (fun e : {e // SameCycle σ d e} => e.1.snd) h
  exact Subtype.ext this
end LeanPool.K5MinorFreeChoosability
