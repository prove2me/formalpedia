-- Prove2me | Definitions.hex_c1.hex_f8.Def_Tile_Construction_Tower_BlockedOccupied
-- name    : Tile_Construction_Tower_BlockedOccupied
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T03:31:42.203561+00:00
-- url     : https://prove2.me/theorems/c1f8c1f5-c89f-4b59-bfee-1b0952c8a04d
-- title:
--   Tile.Construction.Tower.BlockedOccupied
-- statement:
--   Lemma M: the blocked cells of an earlier source are occupied.
--
--   Definition layer of module `Tile.Construction.Tower.BlockedOccupied` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/BlockedOccupied.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_c7.hex_f8.Def_Tile_Construction_Passes_Delay_StationParents_grp

set_option autoImplicit false

namespace Tile.Construction.Tower.BlockedOccupied

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The SELECT physical prefix as a function of the role's parameters. -/
def selPre (side : Fin 4) (odd : Bool) (frame : NativeFrame) (len col : Nat)
    (row : Tile.Construction.Select.Select.Row) (k : Nat) : List (Position 3) :=
  (((cbpData side odd).slots row.b row.bp).take k).map fun slot =>
    frame.place (Position.translate (cbpStationOrigin side odd len col) slot.1)

/-- The return list's cells depend only on the word length, side, parity and column. -/
def retCells (side : Fin 4) (odd : Bool) (len col : Nat) (extra : Bool) : List (Position 3) :=
  if extra then [Position.translate (cbpStationOrigin side odd len col)
      (Tile.Checker.TreeStock.pos 31 2 0)]
  else (Tile.Construction.Passes.Out.BtermLiftJ.bodyM (len-1)).map Prod.fst

/-- The return prior in parameter form. -/
def retPrior (side : Fin 4) (odd : Bool) (frame : NativeFrame) (len col : Nat) (extra : Bool)
    (k : Nat) : List (Position 3) :=
  (if extra then [] else
    [frame.place (Position.translate (cbpStationOrigin side odd len col)
      (Tile.Checker.TreeStock.pos 31 2 0))]) ++
  ((retCells side odd len col extra).take k).map frame.place

section Tower

end Tower

end

end Tile.Construction.Tower.BlockedOccupied


