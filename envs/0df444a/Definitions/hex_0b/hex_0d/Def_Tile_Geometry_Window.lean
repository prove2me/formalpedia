-- Prove2me | Definitions.hex_0b.hex_0d.Def_Tile_Geometry_Window
-- name    : Tile_Geometry_Window
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:12:33.469752+00:00
-- url     : https://prove2.me/theorems/0b0d4ece-ecb0-45c4-be38-084a0d57522f
-- title:
--   Tile.Geometry.Window
-- statement:
--   Windows as total side predicates.
--
--   Definition layer of module `Tile.Geometry.Window` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/Geometry/Window.lean

import Definitions.hex_c1.hex_f9.Def_Tile_Geometry_Face
import Mathlib.Data.Set.Basic

namespace Tile

namespace Geometry

/-- A total partition of lattice cells into two shores. -/
abbrev Window (d : ℕ) := Position d → Bool

namespace Window

end Window

end Geometry

end Tile


