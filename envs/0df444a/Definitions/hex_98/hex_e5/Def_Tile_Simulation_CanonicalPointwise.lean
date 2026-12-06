-- Prove2me | Definitions.hex_98.hex_e5.Def_Tile_Simulation_CanonicalPointwise
-- name    : Tile_Simulation_CanonicalPointwise
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:13:03.244817+00:00
-- url     : https://prove2.me/theorems/98e5662c-37ce-48df-8634-838e0ba4ae0e
-- title:
--   Tile.Simulation.CanonicalPointwise
-- statement:
--   Packaging global canonical fibers as a pointwise simulation.
--
--   Definition layer of module `Tile.Simulation.CanonicalPointwise` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Simulation/CanonicalPointwise.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_d1.hex_c3.Def_Tile_Simulation_FiniteSeedLift
import Definitions.hex_1a.hex_2b.Def_Tile_Simulation_CanonicalReseed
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

namespace CanonicalPointwiseSimulation

/-- Build the canonical pointwise package from one fixed-platform witness,
one global canonical certificate, and the interval invariant for the same
fiber family.

The ordinary simulation field is derived from `certificate`; it is not an
independent premise.  The canonical-tail field uses only global inhabitedness
and the interval restriction theorem, so it introduces no scheduler,
fairness, or computable-choice claim. -/
def ofCertificate
    {simulatorDim targetDim : ℕ} {SimulatorLabel : Type v}
    [DecidableEq SimulatorLabel]
    {platform : TilePlatform simulatorDim SimulatorLabel}
    {temperature : ℕ}
    {slice : Blocks.SliceEmbedding targetDim simulatorDim}
    {target : PackedSystem.{u} targetDim}
    {scale : ℕ+}
    {simulator : System simulatorDim SimulatorLabel}
    {R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort target.Label))}
    (programmed : platform.ProgramsAt temperature simulator)
    (certificate : CanonicalSimulationCertificate
      R slice simulator target.system)
    (invariant : CanonicalReseedInvariant
      R slice simulator target.system certificate.fibers) :
    CanonicalPointwiseSimulation platform temperature slice target where
  pointwise := {
    scale := scale
    simulator := simulator
    programmed := programmed
    representation := R
    simulates := certificate.simulates }
  canonicalTail := by
    intro alpha halpha
    rcases certificate.fibers.inhabited alpha halpha with
      ⟨source, hsource⟩
    exact ⟨⟨source, invariant.tailBasis halpha hsource⟩⟩

end CanonicalPointwiseSimulation

end Simulation

end Tile


