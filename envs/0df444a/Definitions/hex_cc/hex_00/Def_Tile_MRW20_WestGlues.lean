-- Prove2me | Definitions.hex_cc.hex_00.Def_Tile_MRW20_WestGlues
-- name    : Tile_MRW20_WestGlues
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:55:49.308751+00:00
-- url     : https://prove2.me/theorems/cc005ba6-b42e-4f7b-a823-fd080179f41b
-- title:
--   Tile.MRW20.WestGlues
-- statement:
--   MRW20 Lemma 4.2: many south-visible west glues give a shield.
--
--   Definition layer of module `Tile.MRW20.WestGlues` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/MRW20/WestGlues.lean

import Definitions.hex_3d.hex_4e.Def_Tile_MRW20_SpanShield

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths ATAM.Transport2D

variable {Label : Type*} [DecidableEq Label] {S : System 2 Label}
  {P : TypedPath 2 S.glue.interactionLaw}

/-- The horizontal mirror `(x, y) ↦ (−x, y)` of the plane (`d4 (0, true)`). -/
def hflip : LatticeSymmetry 2 := LatticeSymmetry.d4 (0, true)

theorem hflip_dir_west : hflip.dir west = east := rfl

theorem hflip_dir_south : hflip.dir south = south := rfl

theorem hflip_dir_north : hflip.dir north = north := rfl

end MRW20

end Tile


