-- Prove2me | Definitions.hex_4d.hex_de.Def_Tile_ATAM_Connectivity_part2
-- name    : Tile_ATAM_Connectivity_part2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:06:18.072326+00:00
-- url     : https://prove2.me/theorems/4dde5132-3cab-41b0-9d31-2cec4ac0b03d
-- title:
--   Tile.ATAM.Connectivity (part 2)
-- statement:
--   Temperature-one stability and binding connectivity.
--
--   Second part of the definition layer of module `Tile.ATAM.Connectivity` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`. The first part, `Tile_ATAM_Connectivity`, was published with the MRW20 layer and holds the declarations of this module that MRW20 needed; this part adds, verbatim and in source order, the definitions, structures, instances and definition-supporting lemmas of the module that the paper-1 nodes need and the first part does not contain. It imports the first part and declares none of its names. The remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/ATAM/Connectivity.lean

import Definitions.hex_7d.hex_28.Def_Tile_ATAM_Connectivity
import Definitions.hex_55.hex_2a.Def_Tile_ATAM_Binding_part2
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Definitions.hex_d7.hex_3e.Def_Tile_Geometry_Reachability_part2
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace Tile

namespace ATAM

/-- The positive binding relation packaged as a Mathlib simple graph.  This
view is derived from the oriented-face semantics and is used only when graph
APIs such as cycle erasure are useful. -/
def bindingGraph {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState) :
    SimpleGraph (Geometry.Position d) where
  Adj := Bonded law assembly
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.adjacent.ne rfl⟩

@[simp]
theorem bindingGraph_adj {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (p q : Geometry.Position d) :
    (bindingGraph law assembly).Adj p q ↔ Bonded law assembly p q := Iff.rfl

end ATAM

end Tile


