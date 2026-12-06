-- Prove2me | Definitions.hex_97.hex_01.Def_Tile_Geometry_RealPlane_HopfThreeContinua
-- name    : Tile_Geometry_RealPlane_HopfThreeContinua
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:31:40.687196+00:00
-- url     : https://prove2.me/theorems/9701d094-6fa6-4469-bc5a-de82229994cb
-- title:
--   Tile.Geometry.RealPlane.HopfThreeContinua
-- statement:
--   The three-continua separation argument.
--
--   Definition layer of module `Tile.Geometry.RealPlane.HopfThreeContinua` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission. Uses the Jordan-curve development of Álvaro Begué (`schoenflies-lean`, Apache-2.0), imported from its public `Def_Schoenflies_*` bundles.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/Geometry/RealPlane/HopfThreeContinua.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_70.hex_ab.Def_Schoenflies_SimpleArc
import Definitions.hex_a5.hex_a7.Def_Schoenflies_SquareCycle
import Definitions.hex_17.hex_e4.Def_Schoenflies_Concatenate
import Definitions.hex_b5.hex_ae.Def_Schoenflies_Subarc
import Definitions.hex_26.hex_ae.Def_Schoenflies_Topology
import Definitions.hex_e8.hex_1c.Def_Schoenflies_Polygonal
import Definitions.hex_39.hex_b4.Def_Schoenflies_Strip
import Definitions.hex_d8.hex_7c.Def_Schoenflies_StripLocal
import Definitions.hex_a8.hex_bd.Def_Schoenflies_CrosscutCells
import Definitions.hex_24.hex_3d.Def_Schoenflies_TwoArcs
import Definitions.hex_b3.hex_c5.Def_Schoenflies_Realization
import Definitions.hex_fe.hex_62.Def_Schoenflies_Jordan

namespace Tile.Geometry.RealPlane.Hopf

open Set

/-- The horizontal test rays in Hopf's separation argument. -/
def leftRay (p : Schoenflies.Plane) : Set Schoenflies.Plane :=
  {q | q 0 ≤ p 0 ∧ q 1 = p 1}

/-- The rightward horizontal test ray, including its initial point. -/
def rightRay (p : Schoenflies.Plane) : Set Schoenflies.Plane :=
  {q | p 0 ≤ q 0 ∧ q 1 = p 1}

/-- The return from the lower endpoint to the upper endpoint goes down, left,
up past the whole central arc, right, and back down. -/
def returnVertices (a b : Schoenflies.Plane) (x lo hi : ℝ) : List Schoenflies.Plane :=
  [a, Schoenflies.Plane.mk (a 0) lo, Schoenflies.Plane.mk x lo,
    Schoenflies.Plane.mk x hi, Schoenflies.Plane.mk (b 0) hi, b]

end Tile.Geometry.RealPlane.Hopf


