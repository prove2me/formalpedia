-- Prove2me | Definitions.hex_8e.hex_5b.Def_Lean4_directed_map
-- name    : Lean4_directed_map
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T08:13:57.969658+00:00
-- url     : https://prove2.me/theorems/8e5bd3bc-ee1c-50ce-8bbe-e668a1c91872
-- title:
--   directed map
-- statement:
--   Definitions and structural lemmas for directed map, from Arthur742Ramos, adapted with directed-topology helpers by Basold, Bruin, and Lawson (Arthur742Ramos/classical-svk-lean; see pinned Apache-2.0 LICENSE and PROVENANCE.md)'s pinned Classical Seifert-van Kampen theorem for the fundamental groupoid development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_map.lean

import Definitions.hex_f9.hex_66.Def_Lean4_directed_space
set_option autoImplicit true
namespace DirectedMap
def Directed {α β : Type*} [DirectedSpace α] [DirectedSpace β] (f : C(α, β)) : Prop :=
  ∀ ⦃x y : α⦄ (γ : Path x y), IsDipath γ → IsDipath (γ.map f.continuous_toFun)
end DirectedMap
structure DirectedMap (α β : Type*) [DirectedSpace α] [DirectedSpace β] extends ContinuousMap α β where
  protected directed_toFun : DirectedMap.Directed toContinuousMap
notation "D(" α "," β ")" => DirectedMap α β
section
class DirectedMapClass (F : Type*) (α β : outParam <| Type*) [DirectedSpace α] [DirectedSpace β]
  [FunLike F α β] extends ContinuousMapClass F α β : Prop where
  map_directed (f : F) : DirectedMap.Directed (f : C(α, β))
end
export DirectedMapClass (map_directed)
section DirectedMapClass
variable {F α β : Type*} [DirectedSpace α] [DirectedSpace β] [FunLike F α β] [hF : DirectedMapClass F α β]
@[coe] def toDirectedMap (f : F) : D(α, β) := ⟨f, map_directed f⟩
instance : CoeTC F D(α, β) := ⟨toDirectedMap⟩
end DirectedMapClass
variable {α β γ δ : Type*} [DirectedSpace α] [DirectedSpace β] [DirectedSpace γ] [DirectedSpace δ]
namespace DirectedMap
instance instFunLike : FunLike D(α, β) α β where
  coe := fun f => f.toFun
  coe_injective f g h := by
    obtain ⟨⟨_, _⟩, _⟩ := f
    obtain ⟨⟨_, _⟩, _⟩ := g
    congr
instance toDirectedMapClass : DirectedMapClass D(α, β) α β where
  map_continuous := fun f => f.continuous_toFun
  map_directed := fun f => f.directed_toFun
instance : Coe D(α, β) C(α, β) := ⟨fun f => f.toContinuousMap⟩
variable (α)
protected def id : D(α, α) where
  toFun := id
  directed_toFun := fun x y γ γ_path => γ_path
def const (b : β) : D(α, β) where
  toFun := fun _ : α => b
  directed_toFun := fun x y γ _ => isDipath_constant b
variable {α}
def comp (f : D(β, γ)) (g : D(α, β)) : D(α, γ) where
  toFun := f ∘ g
  directed_toFun := fun x y p hp => f.directed_toFun (p.map g.continuous_toFun) (g.directed_toFun p hp)
end DirectedMap


