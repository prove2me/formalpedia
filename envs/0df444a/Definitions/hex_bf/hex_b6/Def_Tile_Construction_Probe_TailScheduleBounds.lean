-- Prove2me | Definitions.hex_bf.hex_b6.Def_Tile_Construction_Probe_TailScheduleBounds
-- name    : Tile_Construction_Probe_TailScheduleBounds
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T04:18:11.273642+00:00
-- url     : https://prove2.me/theorems/bfb694c0-3bb6-4102-8ec2-29b28e912354
-- title:
--   Tile.Construction.Probe.TailScheduleBounds
-- statement:
--   Bounding boxes for the PROBE6 schedule (P5 uniform rely, step 3).
--
--   Definition layer of module `Tile.Construction.Probe.TailScheduleBounds` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Probe/TailScheduleBounds.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_0c.hex_3b.Def_Tile_Construction_Probe_ScheduleIdx

set_option autoImplicit false

namespace Tile.Construction.Probe.ScheduleIdx

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Passes.Driver

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Probe (probeDriver)

open Tile.Construction.Probe.Reset

open Tile.Construction.Probe.Word

open Tile.Construction.Probe.RowFrame

/-- **`SchedCell C M ds q`: `q` is a cell the canonical PROBE6 schedule
writes**, i.e. `q` is the coordinate of some entry of `completeScheduleIdx
C M ds` (equivalently, by `completeSchedule_eq_idx`, of `completeSchedule S
C M ds` for any system `S`). -/
def SchedCell (C M : ℕ) (ds : List Bool) (q : Key) : Prop :=
  q ∈ (completeScheduleIdx C M ds).map Prod.fst

end Tile.Construction.Probe.ScheduleIdx


