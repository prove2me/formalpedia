-- Prove2me | Definitions.hex_55.hex_02.Def_Tile_MRW20_RegionD
-- name    : Tile_MRW20_RegionD
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:50:46.942202+00:00
-- url     : https://prove2.me/theorems/55021937-08f0-4ba4-8b5c-4960f2e5d30a
-- title:
--   Tile.MRW20.RegionD
-- statement:
--   MRW20 region `D` inside the workspace `C`.
--
--   Definition layer of module `Tile.MRW20.RegionD` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/MRW20/RegionD.lean

import Definitions.hex_1a.hex_6c.Def_Tile_MRW20_Dominant

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

section RegionD

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

theorem IsShield.cut_m (h : IsShield S P i j k) : h.cut.m = 4 * (k - i) := glueCut_m

end RegionD

end MRW20

end Tile


