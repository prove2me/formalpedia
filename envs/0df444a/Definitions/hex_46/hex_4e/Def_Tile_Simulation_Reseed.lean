-- Prove2me | Definitions.hex_46.hex_4e.Def_Tile_Simulation_Reseed
-- name    : Tile_Simulation_Reseed
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:15:29.163189+00:00
-- url     : https://prove2.me/theorems/464eb623-b002-45d2-8217-73e5918efcf2
-- title:
--   Tile.Simulation.Reseed
-- statement:
--   Reseeding a simulation at a hereditary canonical fiber.
--
--   Definition layer of module `Tile.Simulation.Reseed` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Simulation/Reseed.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_24.hex_7b.Def_Tile_ATAM_Terminal
import Definitions.hex_16.hex_bc.Def_Tile_Blocks_Representation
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

/-- A hereditary family of future-complete simulator representatives relative
to one target state and one proposed simulator seed.

The fields are constructive obligations, not simulation clauses in disguise:
`reps` is a structural family supplied by a concrete construction; `forward`
must land in the next structural family; and `cofinal` must put a representative
between the proposed seed and every realization.  In particular `root_mem`
makes the family nonempty at the new seed and rules out the empty-family
vacuity available to a bare `ModelsWitness`.  Arbitrary realizations in a
fiber need not be future-complete and are never rolled back: `cofinal` instead
places an earlier selected representative below each such realization, in the
direction required by Definition 2.3. -/
structure CanonicalTailBasis
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator : System simulatorDim SimulatorLabel)
    (target : System targetDim TargetLabel)
    (alpha : target.State) (source : simulator.State) where
  /-- The proposed simulator seed was genuinely reachable from the original
  simulator seed. -/
  source_producible : simulator.Producible source
  /-- The proposed simulator seed decodes exactly to the proposed target
  seed. -/
  source_decodes : R.represented slice source.1 = alpha.1
  /-- Structural canonical representatives for every original target state. -/
  reps : target.State → Set simulator.State
  /-- The proposed simulator seed is itself a canonical representative. -/
  root_mem : source ∈ reps alpha
  /-- Every representative in a relative descendant fiber is reachable from
  the proposed seed and has the advertised decoding. -/
  typed : ∀ {beta : target.State}, target.Produces alpha beta →
    ∀ state ∈ reps beta,
      simulator.Produces source state ∧
        R.represented slice state.1 = beta.1
  /-- Every relative target continuation can be realized while landing in the
  next canonical fiber. -/
  forward : ∀ {beta gamma : target.State},
    target.Produces alpha beta → target.Produces beta gamma →
      ∀ state ∈ reps beta,
        ∃ finish ∈ reps gamma, simulator.Produces state finish
  /-- Every realization above the proposed seed has a canonical predecessor
  in the same relative decoding fiber. -/
  cofinal : ∀ {beta : target.State} {realization : simulator.State},
    target.Produces alpha beta →
      simulator.Produces source realization →
        R.represented slice realization.1 = beta.1 →
          ∃ core ∈ reps beta,
            simulator.Produces source core ∧
              simulator.Produces core realization

namespace CanonicalTailBasis

variable
    {R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel))}
    {slice : Blocks.SliceEmbedding targetDim simulatorDim}
    {simulator : System simulatorDim SimulatorLabel}
    {target : System targetDim TargetLabel}
    {alpha : target.State} {source : simulator.State}

end CanonicalTailBasis

end Simulation

end Tile


