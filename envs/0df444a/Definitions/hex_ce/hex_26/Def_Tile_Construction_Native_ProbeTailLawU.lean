-- Prove2me | Definitions.hex_ce.hex_26.Def_Tile_Construction_Native_ProbeTailLawU
-- name    : Tile_Construction_Native_ProbeTailLawU
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T02:56:03.962552+00:00
-- url     : https://prove2.me/theorems/ce268b15-718e-559d-ac24-21d27c64610e
-- title:
--   Tile.Construction.Native.ProbeTailLawU
-- statement:
--   The P5 stock law in a joint system `U`.
--
--   Definition layer of module `Tile.Construction.Native.ProbeTailLawU` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Native/ProbeTailLawU.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_29.hex_2b.Def_Tile_Construction_Prefix_PrefixReader
import Definitions.hex_b0.hex_15.Def_Tile_Construction_Travel_Word_grp

set_option autoImplicit false

namespace Tile.Construction.Native.ProbeTailLawU

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Probe.CrossBlock Tile.Construction.Passes.Driver

open Tile.Construction.Travel.TdnJ (oneTileSystem)

open Tile.Construction.Travel.TdnJ (oneTileSystem)

/-- The P5 label type. -/
abbrev PLabel := Tile.Construction.Prefix.Q6serGen.Label

/-- The odd Q6SER head tile (the chain's first tile) is a P5 stock tile. -/
theorem headTile_mem : Tile.Construction.Prefix.PrefixReader.headTile ∈
    Tile.Construction.Prefix.Q6serGen.tileSet :=
  (Tile.Checker.TreeStock.Stock.mem_tileSet_iff _).2
    ⟨Tile.Construction.Prefix.Q6serGen.qHead, by decide +kernel, rfl⟩

/-- **The P5 reference system**: the P5 stock and physics, one-tile seed.  Only
its receivers (`incomingTiles`, a function of stock and physics) are used. -/
def refP5 : System 3 PLabel :=
  oneTileSystem (Tile.Checker.TreeStock.physics Tile.Construction.Prefix.Q6serGen.labelCount)
      Tile.Construction.Prefix.Q6serGen.tileSet
    Tile.Construction.Prefix.PrefixReader.headTile headTile_mem

variable {L' : Type} [DecidableEq L']

end Tile.Construction.Native.ProbeTailLawU


