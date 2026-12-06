-- Prove2me | Definitions.hex_d1.hex_c3.Def_Tile_Simulation_FiniteSeedLift
-- name    : Tile_Simulation_FiniteSeedLift
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:29:35.744885+00:00
-- url     : https://prove2.me/theorems/d1c3f101-56a5-4cef-be1c-c86759c1eb53
-- title:
--   Tile.Simulation.FiniteSeedLift
-- statement:
--   Lifting canonical singleton-seed simulations to arbitrary finite seeds.
--
--   Definition layer of module `Tile.Simulation.FiniteSeedLift` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Simulation/FiniteSeedLift.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_a1.hex_2e.Def_Tile_Simulation_IntrinsicUniversality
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

/-- A full target-specific simulation together with a hereditary canonical
tail basis at every target state reachable from the distinguished seed.

The additional field is deliberately stronger than Definition 2.3.  Its
representatives must be reachable from one chosen source state, closed under
all target continuations, and coinitial in every decoding fiber above that
state.  These are construction facts needed for sound reseeding, not extra
semantic axioms of the aTAM. -/
structure CanonicalPointwiseSimulation
    {simulatorDim targetDim : ℕ} {SimulatorLabel : Type v}
    [DecidableEq SimulatorLabel]
    (platform : TilePlatform simulatorDim SimulatorLabel)
    (temperature : ℕ)
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (target : PackedSystem.{u} targetDim) where
  /-- The ordinary target-specific output: scale, initialized simulator,
  representation, and complete simulation proof. -/
  pointwise : PointwiseSimulation platform temperature slice target
  /-- Every target state reachable from the original seed has a simulator
  realization carrying a hereditary canonical tail basis.  The witness is
  proposition-valued because the finite-seed semantic theorem needs only its
  existence at the one target seed being lifted.  Computing the compiled
  scale, simulator seed, and representation is a separate compiler
  obligation and is not encoded by selecting representatives here. -/
  canonicalTail :
    ∀ alpha : target.system.State, target.system.Producible alpha →
      Nonempty (Σ source : pointwise.simulator.State,
        CanonicalTailBasis pointwise.representation slice
          pointwise.simulator target.system alpha source)

/-- Pointwise universality strengthened by canonical tail bases at every
reachable target state.  This is the reusable semantic output expected from
the positive construction before finite-seed lifting. -/
def CanonicalPointwiseUniversalAt
    {simulatorDim targetDim : ℕ} {SimulatorLabel : Type v}
    [DecidableEq SimulatorLabel]
    (platform : TilePlatform simulatorDim SimulatorLabel)
    (temperature : ℕ)
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (targetClass : PackedSystem.{u} targetDim → Prop) : Prop :=
  ∀ target, targetClass target →
    Nonempty (CanonicalPointwiseSimulation platform temperature slice target)

end Simulation

end Tile


