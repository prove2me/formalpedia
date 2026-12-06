-- Prove2me | Definitions.hex_53.hex_2f.Def_Tile_Assembly_Assembly
-- name    : Tile_Assembly_Assembly
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:16:21.733684+00:00
-- url     : https://prove2.me/theorems/532fcaf9-0b94-4f42-83b7-e57e0b09690a
-- title:
--   Tile.Assembly.Assembly
-- statement:
--   Raw configurations versus assemblies.
--
--   Definition layer of module `Tile.Assembly.Assembly` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/Assembly/Assembly.lean

import Definitions.hex_a2.hex_30.Def_Tile_Assembly_GridConfiguration
import Definitions.hex_61.hex_73.Def_Tile_Geometry_Reachability

namespace Tile

namespace ATAM

/-- A raw grid configuration is a source assembly exactly when its occupied
support is nonempty and grid-connected. -/
def IsAssembly {d : ℕ} {α : Type*}
    (c : Configuration (Geometry.Position d) α) : Prop :=
  c.support.Nonempty ∧
    Geometry.ConnectedWithin Geometry.Adjacent c.support

theorem IsAssembly.nonempty {d : ℕ} {α : Type*}
    {c : Configuration (Geometry.Position d) α} (h : IsAssembly c) :
    c.support.Nonempty := h.1

theorem IsAssembly.connected {d : ℕ} {α : Type*}
    {c : Configuration (Geometry.Position d) α} (h : IsAssembly c) :
    Geometry.ConnectedWithin Geometry.Adjacent c.support := h.2

/-- Adding a cell adjacent to old occupied support preserves grid
connectedness. -/
theorem IsAssembly.place_of_occupied_neighbor {d : ℕ} {α : Type*}
    {c : Configuration (Geometry.Position d) α} (hc : IsAssembly c)
    (p : Geometry.Position d) (tile : α) (e : Geometry.Direction d)
    (hneighbor : Geometry.Position.translate e.step p ∈ c.support) :
    IsAssembly (c.place p tile) := by
  let q := Geometry.Position.translate e.step p
  have hpNew : p ∈ (c.place p tile).support := by
    rw [Configuration.support_place]
    exact Set.mem_insert p c.support
  have hqNew : q ∈ (c.place p tile).support := by
    rw [Configuration.support_place]
    exact Set.mem_insert_of_mem p hneighbor
  have hadjPQ : Geometry.Adjacent p q := Geometry.Adjacent.of_step p e
  have hadjQP : Geometry.Adjacent q p := hadjPQ.symm
  have hedgePQ : Geometry.RestrictedEdge Geometry.Adjacent
      (c.place p tile).support p q := ⟨hpNew, hqNew, hadjPQ⟩
  have hedgeQP : Geometry.RestrictedEdge Geometry.Adjacent
      (c.place p tile).support q p := ⟨hqNew, hpNew, hadjQP⟩
  have liftOld {x y : Geometry.Position d}
      (hpath : Relation.ReflTransGen
        (Geometry.RestrictedEdge Geometry.Adjacent c.support) x y) :
      Relation.ReflTransGen
        (Geometry.RestrictedEdge Geometry.Adjacent (c.place p tile).support)
        x y := by
    have hmono : Geometry.RestrictedEdge Geometry.Adjacent c.support ≤
        Geometry.RestrictedEdge Geometry.Adjacent (c.place p tile).support := by
      intro a b hab
      refine ⟨?_, ?_, hab.2.2⟩
      · rw [Configuration.support_place]
        exact Set.mem_insert_of_mem p hab.1
      · rw [Configuration.support_place]
        exact Set.mem_insert_of_mem p hab.2.1
    exact Relation.ReflTransGen.mono hmono x y hpath
  constructor
  · exact ⟨p, hpNew⟩
  · intro x hx y hy
    rw [Configuration.support_place] at hx hy
    rcases hx with rfl | hx
    · rcases hy with rfl | hy
      · exact Relation.ReflTransGen.refl
      · exact (Relation.ReflTransGen.single hedgePQ).trans
          (liftOld (hc.connected hneighbor hy))
    · rcases hy with rfl | hy
      · exact (liftOld (hc.connected hx hneighbor)).trans
          (Relation.ReflTransGen.single hedgeQP)
      · exact liftOld (hc.connected hx hy)

end ATAM

end Tile


