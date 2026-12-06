-- Prove2me | Definitions.hex_ec.hex_18.Def_Tile_Simulation_Dynamics
-- name    : Tile_Simulation_Dynamics
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:17:39.253016+00:00
-- url     : https://prove2.me/theorems/ec182b67-9b20-487a-8d70-5b525e2a9fda
-- title:
--   Tile.Simulation.Dynamics
-- statement:
--   Follows, models, and simulation.
--
--   Definition layer of module `Tile.Simulation.Dynamics` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Simulation/Dynamics.lean

import Definitions.hex_1b.hex_01.Def_Tile_Simulation_Productions

namespace Tile

namespace Simulation

open ATAM

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel] [DecidableEq TargetLabel]

/-- Source Definition 2.2.  Producibility of both simulator endpoints is kept
explicit, exactly as in the displayed source clause. -/
def Follows
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator : System simulatorDim SimulatorLabel)
    (target : System targetDim TargetLabel) : Prop :=
  ∀ ⦃before after : simulator.State⦄,
    simulator.Producible before → simulator.Producible after →
      simulator.Produces before after →
        target.RawProduces (R.represented slice before.1)
          (R.represented slice after.1)

/-- Literal representative-family witness for one target-producible state in
Definition 2.3.  The source does not separately require `reps.Nonempty`. -/
structure ModelsWitness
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
  backward : ∀ {beta : target.State},
    target.Producible beta → target.Produces alpha beta →
      ∀ {before finish : simulator.State},
        simulator.Producible before → simulator.Producible finish →
          simulator.Produces before finish →
            R.represented slice before.1 = alpha.1 →
              R.represented slice finish.1 = beta.1 →
                ∃ source ∈ reps, simulator.Produces source before

/-- Source Definition 2.3. -/
def Models
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator : System simulatorDim SimulatorLabel)
    (target : System targetDim TargetLabel) : Prop :=
  ∀ alpha : target.State, target.Producible alpha →
    Nonempty (ModelsWitness R slice simulator target alpha)

namespace ModelsWitness

variable
    {R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel))}
    {slice : Blocks.SliceEmbedding targetDim simulatorDim}
    {simulator : System simulatorDim SimulatorLabel}
    {target : System targetDim TargetLabel}
    {alpha : target.State}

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

end CofinalModelsWitness

/-- Source Definition 2.4. -/
structure Simulates
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator : System simulatorDim SimulatorLabel)
    (target : System targetDim TargetLabel) : Prop where
  equivalentProductions : EquivalentProductions R slice simulator target
  follows : Follows R slice simulator target
  models : Models R slice simulator target

end Simulation

end Tile


