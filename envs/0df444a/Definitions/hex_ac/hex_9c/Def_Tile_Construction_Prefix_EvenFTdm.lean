-- Prove2me | Definitions.hex_ac.hex_9c.Def_Tile_Construction_Prefix_EvenFTdm
-- name    : Tile_Construction_Prefix_EvenFTdm
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T08:06:40.286609+00:00
-- url     : https://prove2.me/theorems/ac9c8fa3-a1f7-52f1-8857-12deea0360d0
-- title:
--   Tile.Construction.Prefix.EvenFTdm
-- statement:
--   # Label constructors -/.
--
--   Definition layer of module `Tile.Construction.Prefix.EvenFTdm` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/EvenFTdm.lean

import Definitions.hex_41.hex_8f.Def_Tile_Construction_Prefix_EvenFStem

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Prefix.Q6EvenFExclusion

namespace FTdm

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

namespace TdmHard

/-- Every nonblank face of `t` carries a label with a separating stem. -/
def TileStem (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → Stem l

/-- Every placed tile of `L` has stems on all its faces. -/
def MovesStem (L : List Tile.Construction.Passes.Tdm.North.Move) : Prop := ∀ m ∈ L, TileStem m.2

end TdmHard

end FTdm

end Tile.Construction.Prefix.Q6EvenFExclusion


