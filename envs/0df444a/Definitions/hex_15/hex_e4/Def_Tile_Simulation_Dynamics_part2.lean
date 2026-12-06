-- Prove2me | Definitions.hex_15.hex_e4.Def_Tile_Simulation_Dynamics_part2
-- name    : Tile_Simulation_Dynamics_part2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:38:52.222793+00:00
-- url     : https://prove2.me/theorems/15e410fc-1dc7-4c5a-ac86-aa063a12b072
-- title:
--   Tile.Simulation.Dynamics (part 2)
-- statement:
--   Follows, models, and simulation.
--
--   Part 2 of the definition layer of module `Tile.Simulation.Dynamics` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: definitions, structures, instances and definition-supporting lemmas of the module that the Theorem 1.3 nodes need and the earlier parts do not contain, verbatim and in source order. It imports the earlier parts its declarations use and declares none of their names.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Simulation/Dynamics.lean

import Definitions.hex_ec.hex_18.Def_Tile_Simulation_Dynamics
import Definitions.hex_74.hex_40.Def_Tile_ATAM_Sequence_part3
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
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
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

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel] [DecidableEq TargetLabel]

/-- Minimized but equivalent form of a representative-family witness.  The
backward source clause is exactly cofinality in each decoding fiber. -/
structure CofinalModelsWitness
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator : System simulatorDim SimulatorLabel)
    (target : System targetDim TargetLabel)
    (alpha : target.State) where
  reps : Set simulator.State
  typed : ∀ source ∈ reps,
    simulator.Producible source ∧
      R.represented slice source.1 = alpha.1
  forward : ∀ {beta : target.State},
    target.Producible beta → target.Produces alpha beta →
      ∀ source ∈ reps,
        ∃ finish : simulator.State,
          simulator.Producible finish ∧
            R.represented slice finish.1 = beta.1 ∧
              simulator.Produces source finish
  cofinal : ∀ {realization : simulator.State},
    simulator.Producible realization →
      R.represented slice realization.1 = alpha.1 →
        ∃ source ∈ reps, simulator.Produces source realization

/-- Models stated through the cofinal normal form. -/
def CofinalModels
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator : System simulatorDim SimulatorLabel)
    (target : System targetDim TargetLabel) : Prop :=
  ∀ alpha : target.State, target.Producible alpha →
    Nonempty (CofinalModelsWitness R slice simulator target alpha)

namespace ModelsWitness

variable
    {R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel))}
    {slice : Blocks.SliceEmbedding targetDim simulatorDim}
    {simulator : System simulatorDim SimulatorLabel}
    {target : System targetDim TargetLabel}
    {alpha : target.State}

/-- The printed backward clause implies fiber cofinality by taking the
reflexive target production `alpha -> alpha` and the reflexive simulator
production of the arbitrary realization. -/
def toCofinal (w : ModelsWitness R slice simulator target alpha)
    (halpha : target.Producible alpha) :
    CofinalModelsWitness R slice simulator target alpha where
  reps := w.reps
  typed := w.typed
  forward := w.forward
  cofinal := by
    intro realization hrealization hdecode
    have htargetRefl : target.Produces alpha alpha :=
      ATAM.System.FiniteProduces.toProduces target
        (target.dynamics.produces_refl alpha)
    have hsimulatorRefl : simulator.Produces realization realization :=
      ATAM.System.FiniteProduces.toProduces simulator
        (simulator.dynamics.produces_refl realization)
    exact w.backward halpha htargetRefl hrealization hrealization
      hsimulatorRefl hdecode hdecode

end ModelsWitness

namespace CofinalModelsWitness

variable
    {R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel))}
    {slice : Blocks.SliceEmbedding targetDim simulatorDim}
    {simulator : System simulatorDim SimulatorLabel}
    {target : System targetDim TargetLabel}
    {alpha : target.State}

/-- Fiber cofinality immediately supplies the predecessor demanded by every
instance of the printed backward clause. -/
def toLiteral (w : CofinalModelsWitness R slice simulator target alpha) :
    ModelsWitness R slice simulator target alpha where
  reps := w.reps
  typed := w.typed
  forward := w.forward
  backward := by
    intro beta _hbeta _halphaBeta before finish hbefore _hfinish
      _hbeforeFinish hdecodeBefore _hdecodeFinish
    exact w.cofinal hbefore hdecodeBefore

end CofinalModelsWitness

/-- Exact equivalence between source Definition 2.3 and its cofinal fiber
normal form. -/
theorem models_iff_cofinalModels
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator : System simulatorDim SimulatorLabel)
    (target : System targetDim TargetLabel) :
    Models R slice simulator target ↔
      CofinalModels R slice simulator target := by
  constructor
  · intro hmodels alpha halpha
    rcases hmodels alpha halpha with ⟨w⟩
    exact ⟨w.toCofinal halpha⟩
  · intro hmodels alpha halpha
    rcases hmodels alpha halpha with ⟨w⟩
    exact ⟨w.toLiteral⟩

end Simulation

end Tile


