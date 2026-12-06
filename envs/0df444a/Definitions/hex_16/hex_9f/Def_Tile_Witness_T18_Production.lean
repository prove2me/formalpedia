-- Prove2me | Definitions.hex_16.hex_9f.Def_Tile_Witness_T18_Production
-- name    : Tile_Witness_T18_Production
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:18:17.504906+00:00
-- url     : https://prove2.me/theorems/169ff318-165c-412d-b223-cd0ea7637c35
-- title:
--   Tile.Witness.T18.Production
-- statement:
--   Legal production of the Figure-4 normal forms.
--
--   Definition layer of module `Tile.Witness.T18.Production` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Witness/T18/Production.lean

import Definitions.hex_47.hex_0c.Def_Tile_Witness_T18_Shape
import Definitions.hex_75.hex_72.Def_Tile_ATAM_Replay_part2
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Relation
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Basic

namespace Tile

namespace Witness

namespace T18

open ATAM

/-- Unlabeled reachability in the finite Figure-4 control graph. -/
def ShapeStep (before after : Shape) : Prop :=
  ∃ p role, Next before p role after

/-- Shapes obtainable from the singleton seed by finitely many advertised
control transitions. -/
def ShapeReachable (shape : Shape) : Prop :=
  Relation.ReflTransGen ShapeStep initialShape shape

end T18

end Witness

end Tile


