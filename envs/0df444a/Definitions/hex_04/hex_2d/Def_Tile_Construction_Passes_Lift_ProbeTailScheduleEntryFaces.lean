-- Prove2me | Definitions.hex_04.hex_2d.Def_Tile_Construction_Passes_Lift_ProbeTailScheduleEntryFaces
-- name    : Tile_Construction_Passes_Lift_ProbeTailScheduleEntryFaces
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T04:42:28.32724+00:00
-- url     : https://prove2.me/theorems/042de556-5d80-4fee-a265-a7f11a3fb903
-- title:
--   Tile.Construction.Passes.Lift.ProbeTailScheduleEntryFaces
-- statement:
--   Face classification of the PROBE schedule templates (P5 uniform rely, step 4a).
--
--   Definition layer of module `Tile.Construction.Passes.Lift.ProbeTailScheduleEntryFaces` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Lift/ProbeTailScheduleEntryFaces.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_0c.hex_3b.Def_Tile_Construction_Probe_ScheduleIdx

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.ProbeTailScheduleEntryFaces

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Probe.ScheduleIdx

open Tile.Construction.Chain.Chain (Entry Entry.cell)

open Tile.Construction.Probe.Reset (colT)

/-- A face `d` of stock row `tag` is **live** when some stock row can receive
its code across `d` (the receiver fibre is nonempty). -/
def liveB (tag : ℕ) (d : Direction 3) : Bool :=
  !(stock.receiversIdx (stock.rowAt tag) d).isEmpty

/-- The index entries of a chain template (local coordinates). -/
def chainEs (k : CKind) : List IdxEntry := (chainTmpl k).map entryIdx

end Tile.Construction.Passes.Lift.ProbeTailScheduleEntryFaces


