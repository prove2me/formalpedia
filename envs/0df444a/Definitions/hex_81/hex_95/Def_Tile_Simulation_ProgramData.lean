-- Prove2me | Definitions.hex_81.hex_95.Def_Tile_Simulation_ProgramData
-- name    : Tile_Simulation_ProgramData
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:32:00.404811+00:00
-- url     : https://prove2.me/theorems/819585ce-84af-4871-974d-23cd8b3e4990
-- title:
--   Tile.Simulation.ProgramData
-- statement:
--   Runtime program data and its deterministic semantic projections.
--
--   Definition layer of module `Tile.Simulation.ProgramData` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Simulation/ProgramData.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_2f.hex_cb.Def_Tile_Simulation_CanonicalTarget
import Definitions.hex_5f.hex_9b.Def_Tile_Simulation_PlatformIndex
import Mathlib.Algebra.BigOperators.Fin

namespace Tile

namespace Blocks

namespace Representation

/-- A representation ranges in a finite inventory when every defined decode
output is an inventory member.  This is the interface fact connecting a block
decoder's outputs to a target system's tile set; it is stated for arbitrary
representations so that future relabeling transports can reuse it. -/
def RangeIn {simulatorDim targetDim : ℕ} {scale : ℕ+}
    {simulatorTile targetTile : Type*}
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (inventory : Finset targetTile) : Prop :=
  ∀ content tile, R.decode content = some tile → tile ∈ inventory

end Representation

end Blocks

namespace Simulation

open ATAM

universe v

/-- One runtime seed placement: a coordinate vector and a platform tile id.
Coordinates are raw integers and the id points into the fixed platform
numbering, so a placement is dimension-free first-order data. -/
structure SeedPlacementCode where
  coords : List ℤ
  tileId : ℕ

namespace SeedPlacementCode

/-- Seed placements are literally coordinate/id pairs. -/
def equivData : SeedPlacementCode ≃ List ℤ × ℕ where
  toFun entry := (entry.coords, entry.tileId)
  invFun data := ⟨data.1, data.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable SeedPlacementCode :=
  Primcodable.ofEquiv _ equivData

/-- Total deterministic decoding of the placement coordinate at dimension
`d`: missing entries default to `0`, excess entries are ignored.  Seed
validity separately demands arity exactly `d`. -/
def position (d : ℕ) (entry : SeedPlacementCode) : Geometry.Position d :=
  fun i => entry.coords.getD i 0

end SeedPlacementCode

/-- The complete runtime program: the macroblock scale as a predecessor (so
the decoded scale is always positive), the finite simulator seed, and the
complete macroblock decoder table.  Table entry `none` means the block does
not decode; `some t` means target tile id `t`.  A structurally too-short
table behaves as if padded with `none` (`List.getD`), and `DecoderValid`
separately demands the exact complete length. -/
structure ProgramData where
  scalePred : ℕ
  seed : List SeedPlacementCode
  decoder : List (Option ℕ)

namespace ProgramData

/-- Programs are literally tuples of a numeral and two lists. -/
def equivData : ProgramData ≃ ℕ × List SeedPlacementCode × List (Option ℕ) where
  toFun program := (program.scalePred, program.seed, program.decoder)
  invFun data := ⟨data.1, data.2.1, data.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable ProgramData :=
  Primcodable.ofEquiv _ equivData

/-- The decoded macroblock scale `scalePred + 1`.  Storing the predecessor
makes positivity a structural fact of the syntax rather than a validity
clause, so every program decodes to a legal scale. -/
def scale (program : ProgramData) : ℕ+ :=
  ⟨program.scalePred + 1, Nat.succ_pos program.scalePred⟩

@[simp]
theorem scale_val (program : ProgramData) :
    (program.scale : ℕ) = program.scalePred + 1 := (rfl)

variable {d : ℕ} {Label : Type v} [DecidableEq Label]
  {platform : TilePlatform d Label}

/-- Total deterministic decoding of the program seed relative to the fixed
platform numbering.  The first placement whose decoded position matches the
queried cell supplies the tile; out-of-range ids decode to the all-blank
default tile, and unmatched cells stay vacant. -/
def decodeSeed (program : ProgramData) (index : PlatformTileIndex platform) :
    RawAssembly d (GluePort Label) := fun p =>
  match program.seed.find? fun entry => decide (entry.position d = p) with
  | none => none
  | some entry => some (index.decodeTileId entry.tileId)

/-- Occupancy inversion for the decoded program seed: every occupied cell is
decoded from a listed placement whose position decodes to that cell. -/
theorem decodeSeed_eq_some {program : ProgramData}
    {index : PlatformTileIndex platform} {p : Geometry.Position d}
    {tile : TileType d (GluePort Label)}
    (h : program.decodeSeed index p = some tile) :
    ∃ entry ∈ program.seed,
      entry.position d = p ∧ index.decodeTileId entry.tileId = tile := by
  simp only [decodeSeed] at h
  split at h
  · exact absurd h (by simp)
  · next entry hfind =>
      have hpred := List.find?_some hfind
      exact ⟨entry, List.mem_of_find?_eq_some hfind,
        of_decide_eq_true hpred, Option.some.inj h⟩

/-- Raw-seed finiteness from the finite placement list: the decoded program
seed occupies only decoded placement positions.  This holds for every
program, valid or not. -/
theorem decodeSeed_support_finite (program : ProgramData)
    (index : PlatformTileIndex platform) :
    (program.decodeSeed index).support.Finite := by
  apply Set.Finite.subset
    (program.seed.map fun entry => entry.position d).toFinset.finite_toSet
  intro p hp
  rcases hcell : program.decodeSeed index p with _ | tile
  · exact absurd hcell hp
  · rcases decodeSeed_eq_some hcell with ⟨entry, hmem, hpos, _⟩
    exact Finset.mem_coe.mpr
      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨entry, hmem, hpos⟩))

/-- Inventory use for the decoded program seed under in-range placement ids:
every decoded seed tile is a platform tile read through the numbering. -/
theorem decodeSeed_usesOnly (program : ProgramData)
    (index : PlatformTileIndex platform)
    (hlt : ∀ entry ∈ program.seed, entry.tileId < index.tileCount) :
    UsesOnly platform.tileSet (program.decodeSeed index) := by
  intro p tile htile
  rcases decodeSeed_eq_some htile with ⟨entry, hmem, _, htileEq⟩
  rw [← htileEq]
  exact index.decodeTileId_mem (hlt entry hmem)

/-- Well-formedness of a program seed relative to the fixed platform
numbering and an advertised temperature:

* every placement coordinate vector has arity exactly `d`;
* every placement id is in range of the numbering;
* no two placements decode to the same position;
* the decoded seed is a nonempty connected assembly;
* the decoded seed is stable at the advertised temperature under the fixed
  platform's glue physics.

The first three clauses exclude malformed syntax; the last two are the exact
seed obligations of the standard `System` interface, stated about the
deterministic projection itself. -/
structure SeedValid (index : PlatformTileIndex platform) (temperature : ℕ)
    (program : ProgramData) : Prop where
  coords_length : ∀ entry ∈ program.seed, entry.coords.length = d
  tileId_lt : ∀ entry ∈ program.seed, entry.tileId < index.tileCount
  positions_nodup :
    (program.seed.map fun entry => entry.position d).Nodup
  isAssembly : IsAssembly (program.decodeSeed index)
  stable :
    Stable temperature platform.glue.interactionLaw (program.decodeSeed index)

/-- The exact initialized simulator system of a valid program.  Every data
field is either fixed platform data or the deterministic seed projection; the
`SeedValid` witness only discharges the interface proofs. -/
def system (program : ProgramData) (index : PlatformTileIndex platform)
    (temperature : ℕ) (htemperature : 0 < temperature)
    (hvalid : program.SeedValid index temperature) : System d Label where
  glue := platform.glue
  tileSet := platform.tileSet
  seed := program.decodeSeed index
  temperature := temperature
  temperature_pos := htemperature
  seed_finite := program.decodeSeed_support_finite index
  seed_isAssembly := hvalid.isAssembly
  seed_usesOnly := program.decodeSeed_usesOnly index hvalid.tileId_lt
  seed_stable := hvalid.stable

@[simp]
theorem system_glue (program : ProgramData) (index : PlatformTileIndex platform)
    (temperature : ℕ) (htemperature : 0 < temperature)
    (hvalid : program.SeedValid index temperature) :
    (program.system index temperature htemperature hvalid).glue =
      platform.glue := (rfl)

@[simp]
theorem system_tileSet (program : ProgramData)
    (index : PlatformTileIndex platform) (temperature : ℕ)
    (htemperature : 0 < temperature)
    (hvalid : program.SeedValid index temperature) :
    (program.system index temperature htemperature hvalid).tileSet =
      platform.tileSet := (rfl)

@[simp]
theorem system_seed (program : ProgramData) (index : PlatformTileIndex platform)
    (temperature : ℕ) (htemperature : 0 < temperature)
    (hvalid : program.SeedValid index temperature) :
    (program.system index temperature htemperature hvalid).seed =
      program.decodeSeed index := (rfl)

@[simp]
theorem system_temperature (program : ProgramData)
    (index : PlatformTileIndex platform) (temperature : ℕ)
    (htemperature : 0 < temperature)
    (hvalid : program.SeedValid index temperature) :
    (program.system index temperature htemperature hvalid).temperature =
      temperature := (rfl)

/-- Packaging is proof-irrelevant: the initialized simulator depends only on
the program, the numbering, and the advertised temperature. -/
theorem system_proofIrrel (program : ProgramData)
    (index : PlatformTileIndex platform) (temperature : ℕ)
    (htemperature htemperature' : 0 < temperature)
    (hvalid hvalid' : program.SeedValid index temperature) :
    program.system index temperature htemperature hvalid =
      program.system index temperature htemperature' hvalid' := rfl

/-- The initialized simulator programs the fixed platform in the sense of the
intrinsic-universality interface: glue, inventory, and temperature agree
definitionally. -/
theorem system_programsAt (program : ProgramData)
    (index : PlatformTileIndex platform) (temperature : ℕ)
    (htemperature : 0 < temperature)
    (hvalid : program.SeedValid index temperature) :
    platform.ProgramsAt temperature
      (program.system index temperature htemperature hvalid) :=
  ⟨rfl, rfl, rfl⟩

end ProgramData

namespace PlatformTileIndex

variable {d : ℕ} {Label : Type v} [DecidableEq Label]
  {platform : TilePlatform d Label}

/-- The exact length of a complete decoder table at one scale: one entry per
symbol vector over the `scale ^ d` cells of a macroblock. -/
def tableLength (index : PlatformTileIndex platform) (scale : ℕ+) : ℕ :=
  (index.tileCount + 1) ^ ((scale : ℕ) ^ d)

/-- Canonical mixed-radix rank of one finite macroblock content: read every
cell's runtime symbol in canonical offset order and interpret the resulting
digit vector in base `tileCount + 1`.  Foreign tiles read as symbol `0`, so
the rank — hence the decode — is blind to them by construction. -/
def blockRank (index : PlatformTileIndex platform) (scale : ℕ+)
    (content : Blocks.Content d scale (TileType d (GluePort Label))) : ℕ :=
  (finFunctionFinEquiv fun cell : Fin ((scale : ℕ) ^ d) =>
    index.symbolOf (content (finFunctionFinEquiv.symm cell))).1

end PlatformTileIndex

namespace ProgramData

variable {d : ℕ} {Label : Type v} [DecidableEq Label]
  {platform : TilePlatform d Label}

/-- Total deterministic macroblock decoding through the table.  The output
alphabet is the canonical target code's decoded tile type, so the decoder's
semantics is a fixed function of program data, platform numbering, and
target code. -/
def decodeBlock (program : ProgramData) (index : PlatformTileIndex platform)
    {targetDim : ℕ} (code : CanonicalTargetCode targetDim)
    (content : Blocks.Content d program.scale (TileType d (GluePort Label))) :
    Option (TileType targetDim (GluePort code.Label)) :=
  match program.decoder.getD (index.blockRank program.scale content) none with
  | none => none
  | some targetId =>
      if h : targetId < code.tiles.length then
        some (code.decodeTile (code.tiles[targetId]'h))
      else none

/-- Well-formedness of a decoder table relative to the fixed platform
numbering and a canonical target code:

* the table is complete — its length is exactly
  `(tileCount + 1) ^ (scale ^ simulatorDim)`;
* every defined output is an in-range canonical target tile id;
* the induced block decode is monotone under all content extensions: a
  defined decode survives, unchanged, into every extension of its content.

Monotonicity is stated for arbitrary content extensions — including
extensions by tiles outside the fixed platform — exactly matching the
quantification of `Blocks.Representation.valid`. -/
structure DecoderValid (index : PlatformTileIndex platform) {targetDim : ℕ}
    (code : CanonicalTargetCode targetDim) (program : ProgramData) : Prop where
  length_eq : program.decoder.length = index.tableLength program.scale
  output_lt : ∀ output ∈ program.decoder, ∀ targetId : ℕ,
    output = some targetId → targetId < code.tiles.length
  mono : ∀ {small large :
      Blocks.Content d program.scale (TileType d (GluePort Label))},
    Configuration.IsSubconfiguration small large →
      ∀ {tile : TileType targetDim (GluePort code.Label)},
        program.decodeBlock index code small = some tile →
          program.decodeBlock index code large = some tile

/-- The exact block representation of a valid decoder table.  The `decode`
field is the deterministic projection `decodeBlock`; the `DecoderValid`
witness only discharges the monotonicity proof and leaves no trace in the
data. -/
def representation (program : ProgramData) (index : PlatformTileIndex platform)
    {targetDim : ℕ} (code : CanonicalTargetCode targetDim)
    (hvalid : program.DecoderValid index code) :
    Blocks.Representation d targetDim program.scale
      (TileType d (GluePort Label))
      (TileType targetDim (GluePort code.Label)) where
  decode := program.decodeBlock index code
  valid hsub hdecode := hvalid.mono hsub hdecode

@[simp]
theorem representation_decode (program : ProgramData)
    (index : PlatformTileIndex platform) {targetDim : ℕ}
    (code : CanonicalTargetCode targetDim)
    (hvalid : program.DecoderValid index code) :
    (program.representation index code hvalid).decode =
      program.decodeBlock index code := (rfl)

/-- Packaging is proof-irrelevant: the representation depends only on the
program, the numbering, and the target code. -/
theorem representation_proofIrrel (program : ProgramData)
    (index : PlatformTileIndex platform) {targetDim : ℕ}
    (code : CanonicalTargetCode targetDim)
    (hvalid hvalid' : program.DecoderValid index code) :
    program.representation index code hvalid =
      program.representation index code hvalid' := rfl

end ProgramData

end Simulation

end Tile


