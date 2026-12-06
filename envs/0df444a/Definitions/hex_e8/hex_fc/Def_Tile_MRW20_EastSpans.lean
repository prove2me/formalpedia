-- Prove2me | Definitions.hex_e8.hex_fc.Def_Tile_MRW20_EastSpans
-- name    : Tile_MRW20_EastSpans
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:59:25.409266+00:00
-- url     : https://prove2.me/theorems/e8fc73c7-8b53-42c6-bf28-0607d084225b
-- title:
--   Tile.MRW20.EastSpans
-- statement:
--   MRW20 Lemma 4.3, hole-tolerant: east spans on all good columns.
--
--   Definition layer of module `Tile.MRW20.EastSpans` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/MRW20/EastSpans.lean

import Definitions.hex_63.hex_87.Def_Tile_MRW20_Sides
import Definitions.hex_cc.hex_00.Def_Tile_MRW20_WestGlues
import Definitions.hex_0d.hex_41.Def_Tile_Geometry_Planar_SeedBounds

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths ATAM.Transport2D

section Defs

variable {Label : Type*} [DecidableEq Label]

/-- **Row 42, the exceptional columns `E`** (P2 G3.1, A2): glue columns crossed by a unit
segment between two adjacent seed tiles or between `P_0` and an adjacent seed tile. -/
def exceptionalColumns (S : System 2 Label) (P : TypedPath 2 S.glue.interactionLaw) :
    Set ℤ :=
  crossedColumns (seedObstacles S ∪ anchorObstacles S P)

end Defs

section Path

variable {Label : Type*} [DecidableEq Label] {law : Model.InteractionLaw (GluePort Label)}

end Path

variable {Label : Type*} [DecidableEq Label] {S : System 2 Label}
  {P : TypedPath 2 S.glue.interactionLaw}

end MRW20

end Tile


