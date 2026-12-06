-- Prove2me | Definitions.hex_cd.hex_bf.Def_Tile_Construction_Head_EvenFTdn
-- name    : Tile_Construction_Head_EvenFTdn
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:46:56.723361+00:00
-- url     : https://prove2.me/theorems/cdbf6e15-1ed5-502a-b174-b14a4bd6ceb4
-- title:
--   Tile.Construction.Head.EvenFTdn
-- statement:
--   # Tile-level closure -/.
--
--   Definition layer of module `Tile.Construction.Head.EvenFTdn` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Head/EvenFTdn.lean

import Definitions.hex_89.hex_1d.Def_Tile_Construction_Head_EvenOutRegistration_grp

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Head.EvenFExclusion

namespace FTdn

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core

namespace TdnStem

/-- Every present face of the tile carries a label with a separating stem. -/
def TS (t : PhysicalTile 3 String) : Prop := ∀ e l, t e = some l → Stem l

/-- An optional face value is absent or a stemmed label. -/
def OS (v : Option String) : Prop := ∀ l, v = some l → Stem l

end TdnStem

end FTdn

end Tile.Construction.Head.EvenFExclusion


