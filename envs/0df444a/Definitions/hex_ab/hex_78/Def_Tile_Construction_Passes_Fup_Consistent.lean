-- Prove2me | Definitions.hex_ab.hex_78.Def_Tile_Construction_Passes_Fup_Consistent
-- name    : Tile_Construction_Passes_Fup_Consistent
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T04:41:19.661866+00:00
-- url     : https://prove2.me/theorems/ab788fd2-84d9-5c5b-89a6-58ba1150e989
-- title:
--   Tile.Construction.Passes.Fup.Consistent
-- statement:
--   Intrinsic geometry of each original FUP pass.  The actual source tiles and.
--
--   Definition layer of module `Tile.Construction.Passes.Fup.Consistent` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fup/Consistent.lean

import Definitions.hex_c7.hex_f8.Def_Tile_Construction_Passes_Delay_StationParents_grp
import Definitions.hex_08.hex_7f.Def_Tile_Construction_Passes_Cbp_GridNodup

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Consistent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece)

open Tile.Construction.Passes.Cbp.GridNodup

noncomputable section

/-- The original full source row, retaining each physical String tile. -/
def sourceRow (root : Root) (pass : Fin 9) : List StringMove :=
  ((List.finRange (root.fupWord pass).bits.length).flatMap fun c =>
    (Dispatch.SourcePiece.fupStation root pass c).moves) ++
  (Dispatch.SourcePiece.fupPrefix root pass).moves ++
  ((List.finRange (root.fupWord pass).bits.length).flatMap fun s =>
    (Dispatch.SourcePiece.fupSegment root pass s).moves) ++
  (Dispatch.SourcePiece.fupHead root pass).moves

/-- Actual input bits with the fixed grid's padding outside the word domain. -/
def fupBeta (root : Root) (pass : Fin 9) (a : Nat) : Bits :=
  ((root.fupWord pass).bits.getD a false,false,0)

end

end Tile.Construction.Passes.Fup.Consistent


