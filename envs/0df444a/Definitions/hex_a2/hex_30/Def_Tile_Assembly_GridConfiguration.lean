-- Prove2me | Definitions.hex_a2.hex_30.Def_Tile_Assembly_GridConfiguration
-- name    : Tile_Assembly_GridConfiguration
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:14:12.921462+00:00
-- url     : https://prove2.me/theorems/a230365c-2f7c-465d-b98f-b851ec9aac5c
-- title:
--   Tile.Assembly.GridConfiguration
-- statement:
--   Integer-grid configuration operations.
--
--   Definition layer of module `Tile.Assembly.GridConfiguration` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/Assembly/GridConfiguration.lean

import Definitions.hex_b1.hex_be.Def_Tile_Assembly_Configuration
import Definitions.hex_0b.hex_0d.Def_Tile_Geometry_Window

namespace Tile

namespace Configuration

/-- Translate a grid configuration by precomposition with subtraction. -/
def translate {d : ℕ} {α : Type*} (v : Geometry.Position d)
    (c : Configuration (Geometry.Position d) α) :
    Configuration (Geometry.Position d) α :=
  fun p => c (p - v)

end Configuration

end Tile


