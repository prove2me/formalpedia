-- Prove2me | Definitions.hex_9d.hex_d0.Def_Tile_ATAM_FiniteRun
-- name    : Tile_ATAM_FiniteRun
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:26:47.081204+00:00
-- url     : https://prove2.me/theorems/9dd06e98-3a74-4cc6-84b9-b48d5640c373
-- title:
--   Tile.ATAM.FiniteRun
-- statement:
--   Explicit finite placement runs.
--
--   Definition layer of module `Tile.ATAM.FiniteRun` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/ATAM/FiniteRun.lean

import Definitions.hex_1b.hex_24.Def_Tile_ATAM_Sequence

namespace Tile

namespace ATAM

namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- A position and fixed-orientation tile proposed as one chronological
placement.  Legality is supplied by `PlacementRun`, not stored in this data. -/
@[ext]
structure Placement (S : System d Label) where
  position : Geometry.Position d
  tile : TileType d (GluePort Label)

/-- A finite chronological list of genuine one-tile attachments. -/
inductive PlacementRun (S : System d Label) :
    S.State → List S.Placement → S.State → Prop
  | nil (state : S.State) : PlacementRun S state [] state
  | cons {before finish : S.State} {placement : S.Placement}
      {rest : List S.Placement}
      (enabled : S.CanAttach before placement.position placement.tile)
      (tail : PlacementRun S
        (S.attachState before placement.position placement.tile enabled)
        rest finish) :
      PlacementRun S before (placement :: rest) finish

namespace PlacementRun

end PlacementRun

end System

end ATAM

end Tile


