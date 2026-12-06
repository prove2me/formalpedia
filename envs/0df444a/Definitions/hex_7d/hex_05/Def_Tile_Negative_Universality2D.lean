-- Prove2me | Definitions.hex_7d.hex_05.Def_Tile_Negative_Universality2D
-- name    : Tile_Negative_Universality2D
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:55:47.466924+00:00
-- url     : https://prove2.me/theorems/7d05cb5d-3a78-42ca-b44e-92bebbbf1e10
-- title:
--   Tile.Negative.Universality2D
-- statement:
--   Two-dimensional intrinsic-universality corollaries.
--
--   Definition layer of module `Tile.Negative.Universality2D` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Negative/Universality2D.lean

import Definitions.hex_23.hex_55.Def_Tile_Negative_PathReplay
import Definitions.hex_9e.hex_ce.Def_Tile_Negative_ProductionCore
import Definitions.hex_e8.hex_54.Def_Tile_Negative_FiniteAlphabet
import Definitions.hex_a1.hex_2e.Def_Tile_Simulation_IntrinsicUniversality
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
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Basic
import Definitions.hex_77.hex_db.Def_Tile_ATAM_Transitivity
import Mathlib.Computability.TuringMachine.PostTuringMachine
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.ZMod.Defs
import Definitions.hex_12.hex_81.Def_Tile_ATAM_Paths_Compatible
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.RelClasses
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.List.Range
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Int.Interval
import Definitions.hex_ef.hex_4a.Def_Tile_Geometry_Planar_Polygon
import Definitions.hex_2f.hex_e3.Def_Tile_ATAM_Paths_Pump
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic
import Mathlib.Data.Finset.Max
import Mathlib.Combinatorics.Pigeonhole

namespace Tile

namespace Negative

open ATAM

open Simulation

universe u v

/-- The paper's concrete T18 witness as a member of a heterogeneous target
class.  No relabeling or normalization is hidden in this packaging. -/
def t18PackedSystem : PackedSystem.{0} 2 where
  Label := Witness.T18.Glue
  labelDecidableEq := inferInstance
  system := Witness.T18.system

end Negative

end Tile


