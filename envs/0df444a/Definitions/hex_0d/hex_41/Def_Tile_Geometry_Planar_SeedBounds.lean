-- Prove2me | Definitions.hex_0d.hex_41.Def_Tile_Geometry_Planar_SeedBounds
-- name    : Tile_Geometry_Planar_SeedBounds
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:19:10.151459+00:00
-- url     : https://prove2.me/theorems/0d4134af-4c5c-4ccc-978b-be0705fecf96
-- title:
--   Tile.Geometry.Planar.SeedBounds
-- statement:
--   Half-column budget of a connected finite unit-grid set.
--
--   Definition layer of module `Tile.Geometry.Planar.SeedBounds` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/Geometry/Planar/SeedBounds.lean

import Definitions.hex_5f.hex_e8.Def_Tile_Geometry_Planar_Visibility
import Mathlib.Data.Int.Interval

namespace Tile

namespace Geometry

namespace Planar

open Finset

/-- `V` is connected by unit grid adjacency inside `V`. -/
def UnitConnected (V : Finset (Position 2)) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, Relation.ReflTransGen (fun p q => p ∈ V ∧ q ∈ V ∧ Adjacent p q) x y

/-- The half-columns crossed by a collection `O` of horizontal unit segments. -/
def crossedColumns (O : Set Segment) : Set ℤ := {c | ∃ s ∈ O, ∃ r, HorizontalAt s c r}

end Planar

end Geometry

end Tile


