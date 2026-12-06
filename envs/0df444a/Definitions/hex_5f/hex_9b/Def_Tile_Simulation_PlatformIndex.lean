-- Prove2me | Definitions.hex_5f.hex_9b.Def_Tile_Simulation_PlatformIndex
-- name    : Tile_Simulation_PlatformIndex
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:25:41.496036+00:00
-- url     : https://prove2.me/theorems/5f9bfaba-9d82-4b8e-870d-73ba832446d7
-- title:
--   Tile.Simulation.PlatformIndex
-- statement:
--   Runtime numbering of the fixed simulator platform.
--
--   Definition layer of module `Tile.Simulation.PlatformIndex` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Simulation/PlatformIndex.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_a1.hex_2e.Def_Tile_Simulation_IntrinsicUniversality
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.EquivFin

namespace Tile

namespace Simulation

open ATAM

universe v

variable {d : ℕ} {Label : Type v} [DecidableEq Label]

/-- A finite bijective numbering of the fixed platform inventory: a count, a
tile for every id below the count, and proofs that the enumeration is
injective, lands in the inventory, and covers it.  Runtime program data
stores ids into this numbering instead of simulator tiles or glue labels. -/
structure PlatformTileIndex (platform : TilePlatform d Label) where
  tileCount : ℕ
  tileOf : Fin tileCount → TileType d (GluePort Label)
  tileOf_mem : ∀ i, tileOf i ∈ platform.tileSet
  tileOf_injective : Function.Injective tileOf
  tileOf_surjective : ∀ tile ∈ platform.tileSet, ∃ i, tileOf i = tile

namespace PlatformTileIndex

variable {platform : TilePlatform d Label}

/-- Each inventory tile has exactly one runtime id: existence is coverage,
uniqueness is injectivity of the numbering. -/
theorem existsUnique_tileOf (index : PlatformTileIndex platform)
    {tile : TileType d (GluePort Label)} (htile : tile ∈ platform.tileSet) :
    ∃! i, index.tileOf i = tile := by
  rcases index.tileOf_surjective tile htile with ⟨i, hi⟩
  exact ⟨i, hi, fun j hj => index.tileOf_injective (hj.trans hi.symm)⟩

/-- The runtime id of an inventory tile, computed by finite search through
the numbering.  This is the encode direction of the bijection; it is
deterministic because the id is unique. -/
def idOf (index : PlatformTileIndex platform)
    (tile : TileType d (GluePort Label)) (htile : tile ∈ platform.tileSet) :
    Fin index.tileCount :=
  Fintype.choose (fun i => index.tileOf i = tile)
    (index.existsUnique_tileOf htile)

/-- The encode direction is proof-irrelevant in the membership witness. -/
theorem idOf_proofIrrel (index : PlatformTileIndex platform)
    {tile : TileType d (GluePort Label)}
    (htile htile' : tile ∈ platform.tileSet) :
    index.idOf tile htile = index.idOf tile htile' := rfl

/-- Total deterministic decoding of a runtime platform tile id.  Out-of-range
ids decode to the all-blank simulator tile — a fixed default, not a platform
member in general. -/
def decodeTileId (index : PlatformTileIndex platform) (tileId : ℕ) :
    TileType d (GluePort Label) :=
  if h : tileId < index.tileCount then index.tileOf ⟨tileId, h⟩
  else fun _ => none

theorem decodeTileId_of_lt (index : PlatformTileIndex platform) {tileId : ℕ}
    (h : tileId < index.tileCount) :
    index.decodeTileId tileId = index.tileOf ⟨tileId, h⟩ := dif_pos h

/-- In-range ids decode into the fixed platform inventory. -/
theorem decodeTileId_mem (index : PlatformTileIndex platform) {tileId : ℕ}
    (h : tileId < index.tileCount) :
    index.decodeTileId tileId ∈ platform.tileSet := by
  rw [index.decodeTileId_of_lt h]
  exact index.tileOf_mem _

/-- The runtime symbol of one macroblock cell: `0` for empty or foreign,
`i + 1` for platform tile id `i`. -/
def symbolOf (index : PlatformTileIndex platform)
    (cell : Option (TileType d (GluePort Label))) :
    Fin (index.tileCount + 1) :=
  match cell with
  | none => 0
  | some tile =>
      if htile : tile ∈ platform.tileSet then (index.idOf tile htile).succ
      else 0

@[simp]
theorem symbolOf_none (index : PlatformTileIndex platform) :
    index.symbolOf none = 0 := rfl

end PlatformTileIndex

end Simulation

end Tile


