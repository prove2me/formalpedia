-- Prove2me | Definitions.hex_18.hex_61.Def_Tile_Construction_Dispatch_GuideOccupied
-- name    : Tile_Construction_Dispatch_GuideOccupied
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T15:59:55.090039+00:00
-- url     : https://prove2.me/theorems/18610d8f-747c-5692-9245-0f5baaf54bdc
-- title:
--   Tile.Construction.Dispatch.GuideOccupied
-- statement:
--   The station guides and the extra behind a registered dispatch CBP return are earlier cells.
--
--   Definition layer of module `Tile.Construction.Dispatch.GuideOccupied` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Dispatch/GuideOccupied.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_eb.hex_a1.Def_Tile_Construction_Tower_PositiveParent_grp

set_option autoImplicit false

namespace Tile.Construction.Dispatch.GuideOccupied

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain

open Tile.Construction.Tower.EntryAncestry

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame WordVersion cbpData cbpStationOrigin EntryRef CbpColumn)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Occurrence SourcePiece Root CbpExit)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {n : Nat}

/-- A registered last-slot dispatch station of column `j` of phase `phase` of `root`. -/
def DLast (T : Tower raw n) (root : Root) (phase j : Nat) : Prop :=
  ∃ (d : Occurrence) (ph : Fin (root.content.n + 1))
    (col : Fin (root.phaseWord ph.val).bits.length)
    (tr : CbpColumn root.side (root.phaseParity ph.val) (root.phaseStart ph.val)
      (root.phaseWord ph.val).bits col),
    Reg T (.dispatch d : AuthSource code hcode hseed) ∧ d.source = .cbpStation root ph col tr ∧
    ph.val = phase ∧ col.val = j ∧ d.index.val + 1 = d.source.moves.length

end

end Tile.Construction.Dispatch.GuideOccupied


