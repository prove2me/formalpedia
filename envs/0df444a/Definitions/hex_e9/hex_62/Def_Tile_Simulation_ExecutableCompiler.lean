-- Prove2me | Definitions.hex_e9.hex_62.Def_Tile_Simulation_ExecutableCompiler
-- name    : Tile_Simulation_ExecutableCompiler
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:46:57.182494+00:00
-- url     : https://prove2.me/theorems/e9620a45-13e9-47cb-aa2b-8bcdcc26e628
-- title:
--   Tile.Simulation.ExecutableCompiler
-- statement:
--   The executable compiler interface.
--
--   Definition layer of module `Tile.Simulation.ExecutableCompiler` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Simulation/ExecutableCompiler.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_69.hex_07.Def_Tile_Simulation_RelabelTarget
import Mathlib.Computability.Partrec

namespace Tile

namespace Simulation

open ATAM

universe u v

variable {simulatorDim targetDim : ℕ} {SimulatorLabel : Type v}
  [DecidableEq SimulatorLabel]
  {platform : TilePlatform simulatorDim SimulatorLabel}
  {index : PlatformTileIndex platform} {temperature : ℕ}
  {htemperature : 0 < temperature}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {admissible : CanonicalTargetCode targetDim → Prop}

/-- An executable compiler for one fixed platform, numbering,
temperature, and slice, over an admissibility predicate on canonical target
codes.

The input and output types are the fixed first-order carriers of the
foundation layer; `compile_computable` is Mathlib's `Computable` for the
literal `compile` map; and `correct` produces `ProgramAdequate` for the
exact emitted value `compile code` — the seed validity, decoder validity,
and full Definition 2.4 simulation of the deterministic projections of that
program data.  No unrestricted interpreter and no proof-selected output can occur:
every semantic object in the conclusion is a fixed function of
`compile code`, the platform numbering, and the input code. -/
structure ExecutableCompiler (platform : TilePlatform simulatorDim SimulatorLabel)
    (index : PlatformTileIndex platform) (temperature : ℕ)
    (htemperature : 0 < temperature)
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (admissible : CanonicalTargetCode targetDim → Prop) where
  compile : CanonicalTargetCode targetDim → ProgramData
  compile_computable : Computable compile
  correct : ∀ code, admissible code → ∀ hcode : code.Valid,
    ProgramAdequate platform index temperature htemperature slice code hcode
      (compile code)

namespace ExecutableCompiler

/-- The compiled pointwise semantic package at one admissible valid code:
the data-determined `PointwiseSimulation` of the exactly decoded canonical
target, built from the deterministic projections of `compile code`. -/
def toPointwise
    (compiler : ExecutableCompiler platform index temperature htemperature
      slice admissible)
    (code : CanonicalTargetCode targetDim) (hadmissible : admissible code)
    (hcode : code.Valid) :
    PointwiseSimulation platform temperature slice (code.packed hcode) :=
  (compiler.correct code hadmissible hcode).toPointwise

/-- Readback regression: the packaged scale is exactly the scale of the
emitted program value. -/
theorem toPointwise_scale
    (compiler : ExecutableCompiler platform index temperature htemperature
      slice admissible)
    (code : CanonicalTargetCode targetDim) (hadmissible : admissible code)
    (hcode : code.Valid) :
    (compiler.toPointwise code hadmissible hcode).scale =
      (compiler.compile code).scale := rfl

/-- Readback regression: the packaged simulator's raw seed is exactly the
decoded seed of the emitted program value. -/
theorem toPointwise_simulator_seed
    (compiler : ExecutableCompiler platform index temperature htemperature
      slice admissible)
    (code : CanonicalTargetCode targetDim) (hadmissible : admissible code)
    (hcode : code.Valid) :
    (compiler.toPointwise code hadmissible hcode).simulator.seed =
      (compiler.compile code).decodeSeed index := rfl

/-- Readback regression: the packaged local block decoder is exactly the
table projection of the emitted program value. -/
theorem toPointwise_representation_decode
    (compiler : ExecutableCompiler platform index temperature htemperature
      slice admissible)
    (code : CanonicalTargetCode targetDim) (hadmissible : admissible code)
    (hcode : code.Valid) :
    (compiler.toPointwise code hadmissible hcode).representation.decode =
      (compiler.compile code).decodeBlock index code := rfl

end ExecutableCompiler

end Simulation

end Tile


