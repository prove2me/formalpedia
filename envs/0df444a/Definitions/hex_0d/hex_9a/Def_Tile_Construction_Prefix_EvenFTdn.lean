-- Prove2me | Definitions.hex_0d.hex_9a.Def_Tile_Construction_Prefix_EvenFTdn
-- name    : Tile_Construction_Prefix_EvenFTdn
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T08:09:05.924802+00:00
-- url     : https://prove2.me/theorems/0d9aba8d-3ed3-5977-b2c5-f22a7e7675fb
-- title:
--   Tile.Construction.Prefix.EvenFTdn
-- statement:
--   # Tile-level closure -/.
--
--   Definition layer of module `Tile.Construction.Prefix.EvenFTdn` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/EvenFTdn.lean

import Definitions.hex_41.hex_8f.Def_Tile_Construction_Prefix_EvenFStem

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Prefix.Q6EvenFExclusion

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

end Tile.Construction.Prefix.Q6EvenFExclusion


