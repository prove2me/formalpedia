-- Prove2me | Definitions.hex_d7.hex_3e.Def_Tile_Geometry_Reachability_part2
-- name    : Tile_Geometry_Reachability_part2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:02:52.053767+00:00
-- url     : https://prove2.me/theorems/d73e26d0-c507-4243-94fa-9a7a0078d6cb
-- title:
--   Tile.Geometry.Reachability (part 2)
-- statement:
--   Reachability and Boolean path crossing.
--
--   Second part of the definition layer of module `Tile.Geometry.Reachability` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`. The first part, `Tile_Geometry_Reachability`, was published with the MRW20 layer and holds the declarations of this module that MRW20 needed; this part adds, verbatim and in source order, the definitions, structures, instances and definition-supporting lemmas of the module that the paper-1 nodes need and the first part does not contain. It imports the first part and declares none of its names. The remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Geometry/Reachability.lean

import Definitions.hex_61.hex_73.Def_Tile_Geometry_Reachability
import Definitions.hex_70.hex_d6.Def_Tile_Geometry_Window_part2
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Basic
import Mathlib.Logic.Relation

namespace Tile

namespace Geometry

/-- Reflexive-transitive reachability reverses when the underlying edge
relation is symmetric. -/
theorem reflTransGen_symm_of_symm {α : Type*} {R : α → α → Prop}
    (hsymm : ∀ ⦃x y⦄, R x y → R y x) {x y : α}
    (h : Relation.ReflTransGen R x y) : Relation.ReflTransGen R y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hxy hyz ih =>
      exact (Relation.ReflTransGen.single (hsymm hyz)).trans ih

end Geometry

end Tile


