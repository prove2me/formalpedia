-- Prove2me | Definitions.hex_af.hex_6c.Def_Tile_ATAM_TileType
-- name    : Tile_ATAM_TileType
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:10:31.215794+00:00
-- url     : https://prove2.me/theorems/af6c9f71-7ba4-433c-8f35-e23d0752eeb0
-- title:
--   Tile.ATAM.TileType
-- statement:
--   Fixed-orientation faced tile types.
--
--   Definition layer of module `Tile.ATAM.TileType` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/ATAM/TileType.lean

import Definitions.hex_b5.hex_db.Def_Tile_ATAM_Glue
import Definitions.hex_5a.hex_bb.Def_Tile_Geometry_Direction

namespace Tile

namespace ATAM

/-- A fixed-orientation tile type assigns one port state to every direction. -/
abbrev TileType (d : ℕ) (PortState : Type*) :=
  Geometry.Direction d → PortState

/-- Strength formed by a candidate face and the opposite face of its neighbor. -/
def bondStrength {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState)
    (tile neighbor : TileType d PortState) (e : Geometry.Direction d) : ℕ :=
  law.strength (tile e) (neighbor e.opposite)

/-- Reading the same physical bond from the other tile gives the same weight. -/
theorem bondStrength_reverse {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState)
    (tile neighbor : TileType d PortState) (e : Geometry.Direction d) :
    bondStrength law neighbor tile e.opposite =
      bondStrength law tile neighbor e := by
  simp [bondStrength, law.symmetric]

end ATAM

end Tile


