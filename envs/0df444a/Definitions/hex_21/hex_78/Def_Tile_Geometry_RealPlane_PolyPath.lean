-- Prove2me | Definitions.hex_21.hex_78.Def_Tile_Geometry_RealPlane_PolyPath
-- name    : Tile_Geometry_RealPlane_PolyPath
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:12:17.191735+00:00
-- url     : https://prove2.me/theorems/2178f100-0c01-4fa9-89e9-48ae36f15747
-- title:
--   Tile.Geometry.RealPlane.PolyPath
-- statement:
--   Finite polygonal curves in the real plane.
--
--   Definition layer of module `Tile.Geometry.RealPlane.PolyPath` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/Geometry/RealPlane/PolyPath.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Subpath
import Mathlib.Tactic
import Definitions.hex_69.hex_ea.Def_Tile_Geometry_Grid

namespace Tile

namespace Geometry

namespace RealPlane

open Set Function

open scoped unitInterval

abbrev Plane := ℝ × ℝ

universe u v

namespace SimpleLatticePolyline

end SimpleLatticePolyline

end RealPlane

end Geometry

end Tile


