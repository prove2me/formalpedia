-- Prove2me | Definitions.hex_c4.hex_39.Def_Tile_Simulation_CanonicalProgram
-- name    : Tile_Simulation_CanonicalProgram
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:37:50.090455+00:00
-- url     : https://prove2.me/theorems/c439ecbe-098c-461c-94bd-bd541ae4168f
-- title:
--   Tile.Simulation.CanonicalProgram
-- statement:
--   Data-determined pointwise adequacy of a compiled program.
--
--   Definition layer of module `Tile.Simulation.CanonicalProgram` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Simulation/CanonicalProgram.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_81.hex_95.Def_Tile_Simulation_ProgramData

namespace Tile

namespace Simulation

open ATAM

universe v

/-- Semantic adequacy of one runtime program for one canonical target code,
relative to the fixed platform, its numbering, an advertised positive
temperature, and a coordinate slice.  The proposition bundles exactly:

* `seedValid` — the program seed decodes to a legal stable simulator seed;
* `decoderValid` — the decoder table is complete, in-range, and monotone;
* `simulates` — the exact deterministic projections (the initialized system
  `program.system …` and the packaged table representation
  `program.representation …`) fully simulate the exactly decoded target
  `code.system hcode` at scale `program.scale`.

All three fields are propositions about fixed functions of the data; the
later fields consume the earlier witnesses only to *state* the projections,
and packaging proof irrelevance makes the choice of witness immaterial. -/
structure ProgramAdequate {simulatorDim targetDim : ℕ}
    {SimulatorLabel : Type v} [DecidableEq SimulatorLabel]
    (platform : TilePlatform simulatorDim SimulatorLabel)
    (index : PlatformTileIndex platform)
    (temperature : ℕ) (htemperature : 0 < temperature)
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (code : CanonicalTargetCode targetDim) (hcode : code.Valid)
    (program : ProgramData) : Prop where
  seedValid : program.SeedValid index temperature
  decoderValid : program.DecoderValid index code
  simulates :
    Simulates (program.representation index code decoderValid) slice
      (program.system index temperature htemperature seedValid)
      (code.system hcode)

namespace ProgramAdequate

variable {simulatorDim targetDim : ℕ} {SimulatorLabel : Type v}
  [DecidableEq SimulatorLabel]
  {platform : TilePlatform simulatorDim SimulatorLabel}
  {index : PlatformTileIndex platform}
  {temperature : ℕ} {htemperature : 0 < temperature}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {code : CanonicalTargetCode targetDim} {hcode : code.Valid}
  {program : ProgramData}

/-- The data-determined pointwise semantic package: an adequate program
yields the repository's `PointwiseSimulation` for the packaged target, built
exclusively from the deterministic projections of the program data.  Every
component is read back definitionally by the simp theorems below; nothing is
chosen by an interpreter or an existential. -/
def toPointwise
    (adequate : ProgramAdequate platform index temperature htemperature
      slice code hcode program) :
    PointwiseSimulation platform temperature slice (code.packed hcode) where
  scale := program.scale
  simulator := program.system index temperature htemperature adequate.seedValid
  programmed :=
    program.system_programsAt index temperature htemperature adequate.seedValid
  representation := program.representation index code adequate.decoderValid
  simulates := adequate.simulates

/-- The pointwise package is proof-irrelevant in the adequacy witness. -/
theorem toPointwise_proofIrrel
    (adequate adequate' : ProgramAdequate platform index temperature
      htemperature slice code hcode program) :
    adequate.toPointwise = adequate'.toPointwise := rfl

@[simp]
theorem toPointwise_scale
    (adequate : ProgramAdequate platform index temperature htemperature
      slice code hcode program) :
    adequate.toPointwise.scale = program.scale := rfl

@[simp]
theorem toPointwise_simulator
    (adequate : ProgramAdequate platform index temperature htemperature
      slice code hcode program) :
    adequate.toPointwise.simulator =
      program.system index temperature htemperature adequate.seedValid := rfl

/-- The packaged simulator's raw seed is exactly the decoded program seed. -/
@[simp]
theorem toPointwise_simulator_seed
    (adequate : ProgramAdequate platform index temperature htemperature
      slice code hcode program) :
    adequate.toPointwise.simulator.seed = program.decodeSeed index := (rfl)

@[simp]
theorem toPointwise_representation
    (adequate : ProgramAdequate platform index temperature htemperature
      slice code hcode program) :
    adequate.toPointwise.representation =
      program.representation index code adequate.decoderValid := rfl

/-- The packaged representation's local decoder is exactly the deterministic
table projection `decodeBlock`. -/
@[simp]
theorem toPointwise_representation_decode
    (adequate : ProgramAdequate platform index temperature htemperature
      slice code hcode program) :
    adequate.toPointwise.representation.decode =
      program.decodeBlock index code := rfl

/-- The packaged target system is exactly the decoded canonical target. -/
@[simp]
theorem toPointwise_target_system :
    (code.packed hcode).system = code.system hcode := rfl

end ProgramAdequate

end Simulation

end Tile


