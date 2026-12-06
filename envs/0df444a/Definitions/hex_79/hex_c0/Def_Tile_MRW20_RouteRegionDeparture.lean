-- Prove2me | Definitions.hex_79.hex_c0.Def_Tile_MRW20_RouteRegionDeparture
-- name    : Tile_MRW20_RouteRegionDeparture
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T20:09:07.179131+00:00
-- url     : https://prove2.me/theorems/79c0db14-646f-4e20-a806-5f2b0af807d8
-- title:
--   Tile.MRW20.RouteRegionDeparture
-- statement:
--   Claim 3.13: the first departure of `r̂` from `D`.
--
--   Definition layer of module `Tile.MRW20.RouteRegionDeparture` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/MRW20/RouteRegionDeparture.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_ed.hex_a5.Def_Tile_MRW20_RouteRegionReturn
import Definitions.hex_c5.hex_76.Def_Tile_MRW20_Workspace
import Definitions.hex_55.hex_02.Def_Tile_MRW20_RegionD
import Definitions.hex_c3.hex_fc.Def_Tile_MRW20_RouteRegion

namespace Tile

namespace MRW20

namespace Route

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

set_option linter.unusedSectionVars false

section Delta

variable {law : Model.InteractionLaw (GluePort Label)}

/-- `4·P_jP_i` as a translation of the micro grid. -/
def bshPos (P : TypedPath 2 law) (i j : ℕ) : Position 2 := fun c => 4 * backShift P i j c

theorem tau_bshPos (P : TypedPath 2 law) (i j : ℕ) :
    MicroPath.tau (bshPos P i j) = bsh P i j := rfl

end Delta

section Dlt

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

/-- **The cut `δ = d − P_jP_i`.** -/
noncomputable def dlt (h : IsShield S P i j k) : TwoEndedCut := h.cutD.translate (bshPos P i j)

end Dlt

section Turns

end Turns

section Nbrs

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

end Nbrs

section ShieldBase

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

end ShieldBase

section Corner

end Corner

section Reverse

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

end Reverse

section Departure

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

end Departure

end Route

end MRW20

end Tile


