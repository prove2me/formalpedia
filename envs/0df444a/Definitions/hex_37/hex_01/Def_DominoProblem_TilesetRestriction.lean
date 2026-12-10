-- Prove2me | Definitions.hex_37.hex_01.Def_DominoProblem_TilesetRestriction
-- name    : DominoProblem_TilesetRestriction
-- status  : Definition
-- author  : @sockpaprika
-- created : 2026-12-10T17:31:06.280143+00:00
-- url     : https://prove2.me/theorems/370157cf-546b-5c19-9c04-aa21220940bf
-- title:
--   Local restrictions on Wang tilesets
-- statement:
--   NW-determinism means that the north and west colors determine the tile. NW-commutativity means that swapping those two colors preserves membership. SE-identity means that each tile has equal south and east colors. ESW-incompatibility requires different west colors at the endpoints of every matching vertical pair. ESSW-incompatibility imposes that condition on the top and bottom of every matching vertical triple. Both are local conditions on tiles in the set, with no requirement that the pair or triple extend to a plane tiling.
-- source:
--   DominoProblem, Definitions/Def_DominoProblem_TilesetRestriction.lean, revision 44296bd9a133. For the NW and SE predicates and related CircLife restrictions, see Alex P. Klinkhamer, PeriodicDomino/Basic.lean, lines 40–57 (0BSD): https://github.com/ProtocolConvergence/periodic-domino-lean/blob/af6699cbf84ea7e57a0eddcead118c59f0e3dbe9/PeriodicDomino/Basic.lean#L40-L57

import Definitions.hex_86.hex_e8.Def_DominoProblem_WangTile

namespace DominoProblem

/-- The west and north colors together determine the tile. -/
def IsNWDeterministicTileset (s : Tileset) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, a.W = b.W → a.N = b.N → a = b

/-- Swapping a tile's west and north colors gives a tile in the same tileset. -/
def IsNWCommutativeTileset (s : Tileset) : Prop :=
  ∀ t ∈ s, Tile.mk t.N t.W t.S t.E ∈ s

/-- Each tile has the same color on its south and east edges. -/
def IsSEIdenticalTileset (s : Tileset) : Prop :=
  ∀ t ∈ s, t.S = t.E

/-- An ESW path enters eastward through the top tile's west edge, steps south
across a matching edge, and exits west. Its entry and exit colors must differ. -/
def IsESWIncompatibleTileset (s : Tileset) : Prop :=
  ∀ top ∈ s, ∀ bot ∈ s, top.S = bot.N → top.W ≠ bot.W

/-- An ESSW path takes two matching south steps before exiting west.
Its entry and exit colors must differ. -/
def IsESSWIncompatibleTileset (s : Tileset) : Prop :=
  ∀ top ∈ s, ∀ mid ∈ s, ∀ bot ∈ s,
    top.S = mid.N → mid.S = bot.N → top.W ≠ bot.W

end DominoProblem


