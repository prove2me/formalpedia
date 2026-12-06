-- Prove2me | Definitions.hex_75.hex_72.Def_Tile_ATAM_Replay_part2
-- name    : Tile_ATAM_Replay_part2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:13:23.683831+00:00
-- url     : https://prove2.me/theorems/75721821-4839-454c-9089-0286ca6a768a
-- title:
--   Tile.ATAM.Replay (part 2)
-- statement:
--   Collision-free replay.
--
--   Second part of the definition layer of module `Tile.ATAM.Replay` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`. The first part, `Tile_ATAM_Replay`, was published with the MRW20 layer and holds the declarations of this module that MRW20 needed; this part adds, verbatim and in source order, the definitions, structures, instances and definition-supporting lemmas of the module that the paper-1 nodes need and the first part does not contain. It imports the first part and declares none of its names. The remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/ATAM/Replay.lean

import Definitions.hex_19.hex_b8.Def_Tile_ATAM_Replay
import Definitions.hex_45.hex_ed.Def_Tile_ATAM_FiniteRun_part2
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

namespace ATAM

/-- One parent bond that reaches an explicit threshold.  Unlike
`PositiveRouteStep`, this relation is sufficient for path replay at arbitrary
temperature. -/
def ThresholdRouteStep {d : ℕ} {PortState : Type*} (temperature : ℕ)
    (law : Model.InteractionLaw PortState)
    (parent child : Geometry.Position d × TileType d PortState) : Prop :=
  ∃ direction,
    Geometry.Position.translate direction.step child.1 = parent.1 ∧
      temperature ≤ bondStrength law child.2 parent.2 direction

namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- Every finite aTAM history preserves its initial configuration. -/
theorem FiniteProduces.isSubconfiguration (S : System d Label)
    {before after : S.State} (h : S.FiniteProduces before after) :
    Configuration.IsSubconfiguration before.1 after.1 := by
  change Relation.ReflTransGen S.OneStep before after at h
  induction h with
  | refl => exact Configuration.isSubconfiguration_refl before.1
  | tail _ hstep ih => exact ih.trans (hstep.isSubconfiguration S)

end System

end ATAM

end Tile


