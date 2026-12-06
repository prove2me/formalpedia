-- Prove2me | Definitions.hex_a1.hex_2e.Def_Tile_Simulation_IntrinsicUniversality
-- name    : Tile_Simulation_IntrinsicUniversality
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:20:43.224659+00:00
-- url     : https://prove2.me/theorems/a12e090a-6ee7-4247-816d-cd6ee296094f
-- title:
--   Tile.Simulation.IntrinsicUniversality
-- statement:
--   The pointwise core of intrinsic universality.
--
--   Definition layer of module `Tile.Simulation.IntrinsicUniversality` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Simulation/IntrinsicUniversality.lean

import Definitions.hex_ec.hex_18.Def_Tile_Simulation_Dynamics
import Definitions.hex_6c.hex_fd.Def_Tile_ATAM_LocalConsistency

namespace Tile

namespace Simulation

open ATAM

universe u v

/-- A heterogeneous target TAS together with the decidable equality required
by the standard finite-inventory model.  Packing only changes the metalanguage
carrier; it does not quotient or relabel the target system. -/
structure PackedSystem (d : ℕ) where
  Label : Type u
  labelDecidableEq : DecidableEq Label
  system : @System d Label labelDecidableEq

namespace PackedSystem

instance {d : ℕ} (target : PackedSystem.{u} d) :
    DecidableEq target.Label :=
  target.labelDecidableEq

end PackedSystem

/-- The data that the source calls a fixed tile set: glue interaction and a
finite inventory.  A programmable seed and the temperature belong to each
initialized `System`, rather than to this reusable platform. -/
structure TilePlatform (d : ℕ) (Label : Type v) [DecidableEq Label] where
  glue : GluePhysics Label
  tileSet : Finset (TileType d (GluePort Label))

namespace TilePlatform

variable {d : ℕ} {Label : Type v} [DecidableEq Label]

/-- An initialized simulator uses exactly the fixed platform and advertised
temperature.  Its finite stable seed remains free to depend on the target, as
required by the intrinsic-universality definition. -/
structure ProgramsAt (platform : TilePlatform d Label) (temperature : ℕ)
    (simulator : System d Label) : Prop where
  glue_eq : simulator.glue = platform.glue
  tileSet_eq : simulator.tileSet = platform.tileSet
  temperature_eq : simulator.temperature = temperature

end TilePlatform

/-- One target-specific output of the semantic part of an IU compiler:
initialized fixed-platform simulator, positive scale, valid monotone block
representation, and the complete Definition 2.4 simulation proof. -/
structure PointwiseSimulation
    {simulatorDim targetDim : ℕ} {SimulatorLabel : Type v}
    [DecidableEq SimulatorLabel]
    (platform : TilePlatform simulatorDim SimulatorLabel)
    (temperature : ℕ)
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (target : PackedSystem.{u} targetDim) where
  scale : ℕ+
  simulator : System simulatorDim SimulatorLabel
  programmed : platform.ProgramsAt temperature simulator
  representation :
    Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort target.Label))
  simulates : Simulates representation slice simulator target.system

/-- Fixed-platform pointwise universality for a target class.

This asks only for an output at each target and forgets any computability of the
programming functions.  T1IU's definition after Definition 2.4 requires them to be
computable, so there this predicate is weaker than intrinsic universality as
printed and its negation is correspondingly stronger.  MW17 Definition A.6 only
displays the functions `R : C → REPR` and `S : C → A_U,<∞` and states no
computability requirement; for MW17 the pointwise form is what the paper's function
data supplies directly (pointwise witnesses, then classical choice), so
Theorem 1.1 against this predicate does not depend on an unstated requirement. -/
def PointwiseUniversalAt
    {simulatorDim targetDim : ℕ} {SimulatorLabel : Type v}
    [DecidableEq SimulatorLabel]
    (platform : TilePlatform simulatorDim SimulatorLabel)
    (temperature : ℕ)
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (targetClass : PackedSystem.{u} targetDim → Prop) : Prop :=
  ∀ target, targetClass target →
    Nonempty (PointwiseSimulation platform temperature slice target)

/-- The class of every packed aTAM system of the fixed target dimension. -/
def AllATAM {d : ℕ} (_target : PackedSystem.{u} d) : Prop := True

/-- The heterogeneous form of the locally consistent target class used in
Theorem 1.5. -/
def LocallyConsistentATAM {d : ℕ} (target : PackedSystem.{u} d) : Prop :=
  target.system.LocallyConsistent

end Simulation

end Tile


