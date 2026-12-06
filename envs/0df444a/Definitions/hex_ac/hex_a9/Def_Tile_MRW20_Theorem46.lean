-- Prove2me | Definitions.hex_ac.hex_a9.Def_Tile_MRW20_Theorem46
-- name    : Tile_MRW20_Theorem46
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T20:02:07.130802+00:00
-- url     : https://prove2.me/theorems/aca9809f-6630-4cfe-ba2e-ec301bc4cae5
-- title:
--   Tile.MRW20.Theorem46
-- statement:
--   MRW20 Theorem 4.6 with its printed constant.
--
--   Definition layer of module `Tile.MRW20.Theorem46` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/MRW20/Theorem46.lean

import Definitions.hex_e8.hex_fc.Def_Tile_MRW20_EastSpans
import Definitions.hex_47.hex_29.Def_Tile_MRW20_Count_Cone

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths ATAM.Transport2D

variable {Label : Type*} [DecidableEq Label] {S : System 2 Label}
  {P : TypedPath 2 S.glue.interactionLaw}

/-- The rotation `(x, y) ↦ (y, −x)` (`d4 (3, false)`): north goes to east. -/
def rot : LatticeSymmetry 2 := LatticeSymmetry.d4 (3, false)

end MRW20

end Tile


