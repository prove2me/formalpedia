-- Prove2me | Definitions.hex_ed.hex_a5.Def_Tile_MRW20_RouteRegionReturn
-- name    : Tile_MRW20_RouteRegionReturn
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T20:02:49.332438+00:00
-- url     : https://prove2.me/theorems/eda543a3-0a55-49b8-be23-da652ac025ac
-- title:
--   Tile.MRW20.RouteRegionReturn
-- statement:
--   Claim 3.13: returns of the moved-back source block.
--
--   Definition layer of module `Tile.MRW20.RouteRegionReturn` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/MRW20/RouteRegionReturn.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_5d.hex_5e.Def_Tile_MRW20_RouteRegionExchange

namespace Tile

namespace MRW20

namespace Route

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

set_option linter.unusedSectionVars false

section Moved

variable {law : Model.InteractionLaw (GluePort Label)}

/-- `pos(P_n) + P_jP_i`. -/
def bv (P : TypedPath 2 law) (i j n : ℕ) : Position 2 :=
  Position.translate (backShift P i j) (pathPos P n)

/-- `4·P_jP_i` as a micro vector. -/
def bsh (P : TypedPath 2 law) (i j : ℕ) : Point := scale4Position (backShift P i j)

/-- Micro point `s` of `E[P] + P_jP_i`. -/
def Bpt (P : TypedPath 2 law) (i j : ℕ) (s : ℕ) : Point := Ppt P s + bsh P i j

variable {P : TypedPath 2 law} {i j : ℕ}

end Moved

section Ins

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

end Ins

section Deg

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

end Deg

end Route

end MRW20

end Tile

namespace Tile

namespace MRW20

namespace Route

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

set_option linter.unusedSectionVars false

section Returns

variable {law : Model.InteractionLaw (GluePort Label)}

/-- The block `bv_{c+1}, …, bv_{c'−1}`. -/
def blk (P : TypedPath 2 law) (i j c c' : ℕ) : List (Position 2) :=
  (List.range (c' - c - 1)).map fun t => bv P i j (c + 1 + t)

variable {P : TypedPath 2 law} {i j : ℕ}

end Returns

section ReturnsShield

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

end ReturnsShield

end Route

end MRW20

end Tile


