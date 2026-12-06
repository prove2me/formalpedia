-- Prove2me | Definitions.hex_63.hex_5d.Def_Tile_MRW20_Main
-- name    : Tile_MRW20_Main
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:46:08.009752+00:00
-- url     : https://prove2.me/theorems/635d2a3f-e52f-4160-9201-aed8d565134f
-- title:
--   Tile.MRW20.Main
-- statement:
--   MRW20 Theorem 1.1 from Theorem 4.6.
--
--   Definition layer of module `Tile.MRW20.Main` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/MRW20/Main.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_47.hex_58.Def_Tile_MRW20_Transport
import Definitions.hex_2c.hex_74.Def_Tile_MRW20_Spans
import Definitions.hex_47.hex_29.Def_Tile_MRW20_Count_Cone
import Definitions.hex_0d.hex_41.Def_Tile_Geometry_Planar_SeedBounds

namespace Tile

namespace MRW20

open Geometry ATAM ATAM.Paths ATAM.Paths.TypedWord ATAM.Transport2D

open ATAM.Transport2D.LatticeSymmetry

variable {Label : Type*} [DecidableEq Label]

/-- **Row 37** (mrw. 116, 2427): the printed constant `(8|T|)^(4|T|+1)(5|σ|+6)`. -/
def theorem11Bound (t s : ℕ) : ℕ := (8 * t) ^ (4 * t + 1) * (5 * s + 6)

/-- **Row 45 interface** (Theorem 4.6, mrw. 2605–2607, as applied in node 37): for every
temperature-one system and producible path whose final tile is the unique easternmost tile
of the path and lies at least `(4|T|)^(4|T|+1)(4|σ|+6)` east of every seed tile, the path is
pumpable or fragile.  (Seed tiles are then strictly west of the final tile as well.) -/
def Theorem46 (Label : Type*) [DecidableEq Label] : Prop :=
  ∀ (S : System 2 Label) (P : TypedPath 2 S.glue.interactionLaw),
    S.TemperatureOne → ProduciblePath S P →
    (∀ z ∈ P.nodes, z ≠ P.last → z.1 0 < P.last.1 0) →
    (∀ q ∈ S.seed.support,
      (theorem46Bound S.tileSet.card S.seed.support.ncard : ℤ) ≤ P.last.1 0 - q 0) →
    Pumpable S P ∨ FragilePath S P

namespace Example

end Example

end MRW20

end Tile


