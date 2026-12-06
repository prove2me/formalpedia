-- Prove2me | Definitions.hex_1a.hex_2b.Def_Tile_Simulation_CanonicalReseed
-- name    : Tile_Simulation_CanonicalReseed
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:07:34.933554+00:00
-- url     : https://prove2.me/theorems/1a2b9b7f-027d-40ce-88d0-2c7715c44d9b
-- title:
--   Tile.Simulation.CanonicalReseed
-- statement:
--   Restricting global canonical fibers after reseeding.
--
--   Definition layer of module `Tile.Simulation.CanonicalReseed` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Simulation/CanonicalReseed.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_79.hex_27.Def_Tile_Simulation_CanonicalSimulation
import Definitions.hex_46.hex_4e.Def_Tile_Simulation_Reseed
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Tile

namespace Simulation

open ATAM

universe u v

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel : Type v} {TargetLabel : Type u}
  [DecidableEq SimulatorLabel] [DecidableEq TargetLabel]

namespace CanonicalFiberFamily

variable
    {R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel))}
    {slice : Blocks.SliceEmbedding targetDim simulatorDim}
    {simulator : System simulatorDim SimulatorLabel}
    {target : System targetDim TargetLabel}

/-- The canonical representatives of `beta` that remain reachable after
choosing `source` as a new simulator seed. -/
def tailReps
    (fibers : CanonicalFiberFamily R slice simulator target)
    (source : simulator.State) (beta : target.State) : Set simulator.State :=
  {state | state ∈ fibers.reps beta ∧ simulator.Produces source state}

end CanonicalFiberFamily

/-- Hereditary interval cofinality for a global canonical-fiber family.

For every target descendant and every matching realization above a selected
canonical source, `interval_core` places another global canonical
representative in the closed reachability interval from the source to that
realization.  This property is strictly stronger than the global cofinality
used by `Models`: the latter does not require its representative to remain
above the selected source. -/
structure CanonicalReseedInvariant
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator : System simulatorDim SimulatorLabel)
    (target : System targetDim TargetLabel)
    (fibers : CanonicalFiberFamily R slice simulator target) : Prop where
  /-- A source-reachable realization contains a canonical checkpoint in the
  same target fiber which is also reachable from the selected source. -/
  interval_core :
    ∀ {alpha beta : target.State} {source realization : simulator.State},
      target.Producible alpha →
      source ∈ fibers.reps alpha →
      target.Produces alpha beta →
      simulator.Produces source realization →
      R.represented slice realization.1 = beta.1 →
      ∃ core : simulator.State,
        core ∈ fibers.reps beta ∧
          simulator.Produces source core ∧
            simulator.Produces core realization

namespace CanonicalReseedInvariant

variable
    {R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel))}
    {slice : Blocks.SliceEmbedding targetDim simulatorDim}
    {simulator : System simulatorDim SimulatorLabel}
    {target : System targetDim TargetLabel}
    {fibers : CanonicalFiberFamily R slice simulator target}

/-- Restricting a global canonical family to descendants of one canonical
source yields the hereditary tail basis required by the reseeding theorem.

The global `typed` and `forward` fields supply relative typing and continuation
closure.  Broad production transitivity keeps each lifted representative above
the selected source.  The new interval-core field is used only for relative
cofinality. -/
def tailBasis
    (invariant : CanonicalReseedInvariant R slice simulator target fibers)
    {alpha : target.State} {source : simulator.State}
    (halpha : target.Producible alpha)
    (hsource : source ∈ fibers.reps alpha) :
    CanonicalTailBasis R slice simulator target alpha source where
  source_producible := (fibers.typed halpha source hsource).1
  source_decodes := (fibers.typed halpha source hsource).2
  reps := fibers.tailReps source
  root_mem := by
    refine ⟨hsource, ?_⟩
    exact ATAM.System.FiniteProduces.toProduces simulator
      (simulator.dynamics.produces_refl source)
  typed := by
    intro beta halphaBeta state hstate
    have hbeta : target.Producible beta :=
      halpha.trans target halphaBeta
    exact ⟨hstate.2, (fibers.typed hbeta state hstate.1).2⟩
  forward := by
    intro beta gamma halphaBeta hbetaGamma state hstate
    have hbeta : target.Producible beta :=
      halpha.trans target halphaBeta
    rcases fibers.forward hbeta hbetaGamma state hstate.1 with
      ⟨finish, hfinish, hstateFinish⟩
    refine ⟨finish, ⟨hfinish, ?_⟩, hstateFinish⟩
    exact hstate.2.trans simulator hstateFinish
  cofinal := by
    intro beta realization halphaBeta hsourceRealization hdecode
    rcases invariant.interval_core halpha hsource halphaBeta
        hsourceRealization hdecode with
      ⟨core, hcore, hsourceCore, hcoreRealization⟩
    exact ⟨core, ⟨hcore, hsourceCore⟩, hsourceCore, hcoreRealization⟩

end CanonicalReseedInvariant

end Simulation

end Tile


