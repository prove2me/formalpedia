-- Prove2me | Definitions.hex_e9.hex_37.Def_Tile_Construction_Seed_CodeBuilderSeed_part2
-- name    : Tile_Construction_Seed_CodeBuilderSeed_part2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T04:44:47.652324+00:00
-- url     : https://prove2.me/theorems/e9374d6b-5caf-4755-920b-58c3c11b26bd
-- title:
--   Tile.Construction.Seed.CodeBuilderSeed (part 2)
-- statement:
--   Code-indexed R5 macroseed producer.
--
--   Part 2 of the definition layer of module `Tile.Construction.Seed.CodeBuilderSeed` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: definitions, structures, instances and definition-supporting lemmas of the module that the Theorem 1.3 nodes need and the earlier parts do not contain, verbatim and in source order. It imports the earlier parts its declarations use and declares none of their names. It imports the statement(s) of `Tile_Construction_Seed_CodeBuilderSeed_codeSeedProgram_valid`, which must be Proved before it is published.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Seed/CodeBuilderSeed.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_6e.hex_06.Def_Tile_Construction_Model_DecodeTables
import Theorems.hex_1e.hex_e4.Thm_Tile_Construction_Seed_CodeBuilderSeed_codeSeedProgram_valid

set_option autoImplicit false

namespace Tile.Construction.Seed.CodeBuilderSeed

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Seed.MacroSeedValid

open Tile.Construction.Seed.MacroSeedGlue (mapTile)

open Tile.Construction.Model.CodeBuilderTables

variable {L : Type} [DecidableEq L] {platform : TilePlatform 3 L}

/-- Combine the code-sized emitted seed with supplied native decoder tables. -/
noncomputable def codeDataOfSeed (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (index : PlatformTileIndex platform) (D : R5DecodeTables (L := L) code hcode)
    (ι : ℕ × Fin 4 → L) (scalePred : ℕ) (decoder : List (Option ℕ))
    (y₀ : Position 2) (mask : Fin 4 → Bool) (words : Fin 4 → List Bool)
    (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 code.tiles.length)
    (hstockC : ∀ t ∈ centreTiles mask,
      mapTile (ι ∘ sideLabel 0) t ∈ platform.tileSet)
    (hstockS : ∀ k, mask k = true → ∀ t, SideKey t →
      mapTile (ι ∘ sideLabel k) (rotateTile (qt k) t) ∈ platform.tileSet)
    (hglue : ∀ a, 0 < platform.glue.strength (ι a)) :
    Tile.Construction.Model.Witness.R5CodeData platform index code hcode :=
  D.toCodeData index (codeSeedProgram code index ι scalePred decoder y₀ mask words)
    (codeSeedProgram_valid code index ι scalePred decoder y₀ mask words
      hlen hstockC hstockS hglue)

end Tile.Construction.Seed.CodeBuilderSeed


