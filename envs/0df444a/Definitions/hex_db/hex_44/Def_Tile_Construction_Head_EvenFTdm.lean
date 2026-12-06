-- Prove2me | Definitions.hex_db.hex_44.Def_Tile_Construction_Head_EvenFTdm
-- name    : Tile_Construction_Head_EvenFTdm
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:10:37.989258+00:00
-- url     : https://prove2.me/theorems/db44b19a-cdb2-5642-84a2-a52dc4c34e78
-- title:
--   Tile.Construction.Head.EvenFTdm
-- statement:
--   # Label constructors -/.
--
--   Definition layer of module `Tile.Construction.Head.EvenFTdm` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Head/EvenFTdm.lean

import Definitions.hex_89.hex_1d.Def_Tile_Construction_Head_EvenOutRegistration_grp

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Head.EvenFExclusion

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

end Tile.Construction.Head.EvenFExclusion


