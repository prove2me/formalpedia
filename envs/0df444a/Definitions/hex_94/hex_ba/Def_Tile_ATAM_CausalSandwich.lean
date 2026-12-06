-- Prove2me | Definitions.hex_94.hex_ba.Def_Tile_ATAM_CausalSandwich
-- name    : Tile_ATAM_CausalSandwich
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:40:22.47861+00:00
-- url     : https://prove2.me/theorems/94ba83c6-1112-4e1e-8ac5-ed5f311eda83
-- title:
--   Tile.ATAM.CausalSandwich
-- statement:
--   Finite causal sandwiches.
--
--   Definition layer of module `Tile.ATAM.CausalSandwich` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/ATAM/CausalSandwich.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_0e.hex_16.Def_Tile_ATAM_CausalProjection
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation

namespace Tile

namespace ATAM

namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- A finite causal sandwich records a retained source-order subtrace together
with its exact physical position between the source and the original realized
state.  The final field certifies that every omitted source event can still be
replayed from the retained core. -/
structure FiniteCausalSandwich {S : System d Label}
    {start realization : S.State} {placements : List S.Placement}
    (run : S.PlacementRun start placements realization)
    (keep : Finset (S.PlacementOccurrence placements)) where
  /-- The state reached after replaying exactly the retained occurrences. -/
  core : S.State
  /-- The retained occurrences form a genuine placement run in their original
  source order. -/
  retainedRun : S.PlacementRun start
    (S.retainedPlacements placements keep) core
  /-- Every tile in the retained core occurs in the original realization. -/
  belowRealization :
    Configuration.IsSubconfiguration core.1 realization.1
  /-- The omitted source events can be replayed to recover the exact original
  realization. -/
  replayToRealization : S.FiniteProduces core realization

namespace FiniteCausalSandwich

end FiniteCausalSandwich

namespace PlacementRun

/-- Physical support closure is sufficient to place a retained core between
the source and realization of a finite placement run.  Semantic dependencies
are not used by this generic attachment argument. -/
theorem exists_finiteCausalSandwich_of_supportClosed (S : System d Label)
    {start realization : S.State} {placements : List S.Placement}
    (run : S.PlacementRun start placements realization)
    (certificate : S.PlacementDependencyCertificate run)
    (keep : Finset (S.PlacementOccurrence placements))
    (hkeep : certificate.SupportClosed keep) :
    Nonempty (S.FiniteCausalSandwich run keep) := by
  rcases run.exists_projection_of_supportClosed S certificate keep hkeep with
    ⟨projection⟩
  exact ⟨{
    core := projection.state
    retainedRun := projection.projectedRun
    belowRealization := projection.belowSource
    replayToRealization := projection.replaySourceFinish
  }⟩

/-- Full dependency downward closure yields a finite causal sandwich by first
forgetting the semantic edges and retaining the certified physical supports.
The resulting core still follows the selected occurrences in source order. -/
theorem exists_finiteCausalSandwich (S : System d Label)
    {start realization : S.State} {placements : List S.Placement}
    (run : S.PlacementRun start placements realization)
    (certificate : S.PlacementDependencyCertificate run)
    (keep : Finset (S.PlacementOccurrence placements))
    (hkeep : certificate.DownwardClosed keep) :
    Nonempty (S.FiniteCausalSandwich run keep) :=
  run.exists_finiteCausalSandwich_of_supportClosed S certificate keep
    hkeep.supportClosed

end PlacementRun

end System

end ATAM

end Tile


