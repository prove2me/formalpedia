-- Prove2me | Definitions.hex_5a.hex_55.Def_Tile_Construction_Passes_Fan_Consistent
-- name    : Tile_Construction_Passes_Fan_Consistent
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T04:46:38.948834+00:00
-- url     : https://prove2.me/theorems/5a55b75c-bb77-4a6d-ad7d-c6eac7a51d2f
-- title:
--   Tile.Construction.Passes.Fan.Consistent
-- statement:
--   Exact original FAN source projection onto the existing checked FAN grid.
--
--   Definition layer of module `Tile.Construction.Passes.Fan.Consistent` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/Consistent.lean

import Definitions.hex_9b.hex_b6.Def_Tile_Construction_Passes_Fan_Level
import Definitions.hex_08.hex_0f.Def_Tile_Construction_Transport_BayWord

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Consistent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece)

open Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Fan.Level

noncomputable section

/-- The original FAN full-tile source list toward its actual bay. -/
def sourceRow (root : Root) (bay : Fin 3) : List StringMove :=
  ((List.finRange root.fanWord.bits.length).flatMap fun c =>
    (Dispatch.SourcePiece.fanStation root c).moves) ++
  Dispatch.fanReset root.side root.fanParity root.fanWord.bits.length ++
  (Dispatch.fanHead root.side root.fanParity).take (Tile.Construction.Passes.Fan.HeadBays.bayForkNat
      bay+1) ++
  (Dispatch.SourcePiece.fanGate root (Tile.Construction.Transport.BayWord.fanFinalState_done root)
      bay).moves

/-- Read bit and original control-state class, padded only outside the word. -/
def fanBeta (root : Root) (a : Nat) : Bits :=
  if h : a < root.fanWord.bits.length then
    (root.fanWord.bits[a]'h,false,stateClass (root.fanStateAt a)) else (false,false,0)

end

end Tile.Construction.Passes.Fan.Consistent


