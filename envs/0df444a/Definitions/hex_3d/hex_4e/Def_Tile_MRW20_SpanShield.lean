-- Prove2me | Definitions.hex_3d.hex_4e.Def_Tile_MRW20_SpanShield
-- name    : Tile_MRW20_SpanShield
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:51:23.945221+00:00
-- url     : https://prove2.me/theorems/3d4e1713-1c8c-4a58-ad5c-21e5e3dd90f2
-- title:
--   Tile.MRW20.SpanShield
-- statement:
--   MRW20 Lemma 4.5: two equal-class spans give a shield.
--
--   Definition layer of module `Tile.MRW20.SpanShield` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/MRW20/SpanShield.lean

import Definitions.hex_63.hex_87.Def_Tile_MRW20_Sides
import Definitions.hex_14.hex_9f.Def_Tile_ATAM_Transport2D

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths ATAM.Transport2D

variable {Label : Type*} [DecidableEq Label] {S : System 2 Label}
  {P : TypedPath 2 S.glue.interactionLaw}

/-- The vertical mirror `(x, y) ↦ (x, −y)` of the plane (`d4 (2, true)`). -/
def vflip : LatticeSymmetry 2 := LatticeSymmetry.d4 (2, true)

theorem vflip_dir_north : vflip.dir north = south := rfl

theorem vflip_dir_south : vflip.dir south = north := rfl

theorem vflip_dir_east : vflip.dir east = east := rfl

section Flip

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}

end Flip

end MRW20

end Tile


