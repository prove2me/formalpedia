-- Prove2me | Definitions.hex_7c.hex_77.Def_Tile_Construction_Passes_Fan_OutApart
-- name    : Tile_Construction_Passes_Fan_OutApart
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T07:18:42.117026+00:00
-- url     : https://prove2.me/theorems/7c776357-74d9-5fe6-99b1-547f6d630ecf
-- title:
--   Tile.Construction.Passes.Fan.OutApart
-- statement:
--   The delivery FAN misses the OUT pass of every bay.
--
--   Definition layer of module `Tile.Construction.Passes.Fan.OutApart` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/OutApart.lean

import Definitions.hex_5a.hex_55.Def_Tile_Construction_Passes_Fan_Consistent
import Definitions.hex_a4.hex_40.Def_Tile_Construction_Passes_Fan_OutLevel

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.OutApart

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove WordVersion cbpData)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingLegs (Seg segAt legAt)

open Tile.Construction.Passes.Cbp.GridNodup (Bits X LevelData pairOK up)

open Tile.Construction.Passes.Fan.Level (fanLevel stateClass)

open Tile.Construction.Passes.Cbp.Level (cbpLevel)

open Tile.Construction.Passes.Fan.OutLevel (fanBay couple)

noncomputable section

section Bterm

open Tile.Construction.Passes.Out.BtermLiftJ (tailC segC segsC headPiece sh)

end Bterm

/-- The column bits used for an OUT move: the actual station bits at a station column, the
FAN output elsewhere. -/
def outBeta (ρ : Root) (b : Fin 3) (c : ℕ) (d : Bits) (a : ℕ) : Bits :=
  if a = c then d else (fanBay b (Tile.Construction.Passes.Fan.Consistent.fanBeta ρ a).1
    (Tile.Construction.Passes.Fan.Consistent.fanBeta ρ a).2.2, false, 0)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

end

end Tile.Construction.Passes.Fan.OutApart


