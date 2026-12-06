-- Prove2me | Definitions.hex_61.hex_73.Def_Tile_Geometry_Reachability
-- name    : Tile_Geometry_Reachability
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:14:31.627199+00:00
-- url     : https://prove2.me/theorems/617351c9-1c41-49ce-9035-1c5d7d9b45e4
-- title:
--   Tile.Geometry.Reachability
-- statement:
--   Reachability and Boolean path crossing.
--
--   Definition layer of module `Tile.Geometry.Reachability` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/Geometry/Reachability.lean

import Definitions.hex_0b.hex_0d.Def_Tile_Geometry_Window
import Mathlib.Logic.Relation

namespace Tile

namespace Geometry

/-- Restrict an edge relation to endpoints lying in a specified set. -/
def RestrictedEdge {α : Type*} (R : α → α → Prop) (S : Set α) :
    α → α → Prop := fun x y => x ∈ S ∧ y ∈ S ∧ R x y

/-- Every two members of a set are connected by the restricted relation. -/
def ConnectedWithin {α : Type*} (R : α → α → Prop) (S : Set α) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S →
    Relation.ReflTransGen (RestrictedEdge R S) x y

/-- A relation path whose endpoints receive different Boolean values contains
an actual side-changing edge. No planarity or picture is used. -/
theorem exists_crossing_of_reflTransGen {α : Type*} {R : α → α → Prop}
    {w : α → Bool} {a b : α} (hpath : Relation.ReflTransGen R a b)
    (hside : w a ≠ w b) :
    ∃ x y, R x y ∧ w x ≠ w y := by
  revert hside
  induction hpath using Relation.ReflTransGen.head_induction_on with
  | refl =>
      intro h
      exact (h rfl).elim
  | @head a c hac _ ih =>
      intro hab
      by_cases hacross : w a ≠ w c
      · exact ⟨a, c, hac, hacross⟩
      · have heq : w a = w c := of_not_not hacross
        exact ih (fun hcb => hab (heq.trans hcb))

end Geometry

end Tile


