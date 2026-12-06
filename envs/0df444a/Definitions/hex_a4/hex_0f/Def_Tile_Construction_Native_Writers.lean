-- Prove2me | Definitions.hex_a4.hex_0f.Def_Tile_Construction_Native_Writers
-- name    : Tile_Construction_Native_Writers
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T04:39:25.209731+00:00
-- url     : https://prove2.me/theorems/a40f1385-0344-597f-a356-35c3e699467a
-- title:
--   Tile.Construction.Native.Writers
-- statement:
--   A general-`n` value of `Tile.Construction.Model.ServiceModel.R5Writers` (BOARD P2, M1.1).
--
--   Definition layer of module `Tile.Construction.Native.Writers` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Native/Writers.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_2f.hex_a1.Def_Tile_Construction_Model_ServiceSeam
import Definitions.hex_bb.hex_4e.Def_Tile_Construction_Chain_RegionOwned
import Definitions.hex_a6.hex_67.Def_Tile_Construction_Intake_MigratedCore_grp
import Definitions.hex_0c.hex_3b.Def_Tile_Construction_Probe_ScheduleIdx
import Definitions.hex_63.hex_36.Def_Tile_Construction_Intake_LaneExtra

set_option autoImplicit false

namespace Tile.Construction.Native.Writers

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3)

open Tile.Construction.Probe.CrossBlock

open Tile.Construction.Model.ServiceInstallLayout

open Tile.Construction.Chain.RetentionCommit (InStrip InCube at_)

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Probe.ScheduleIdx (IdxEntry chainIdx chainRouteIdx)

open Tile.Construction.Intake.Lane (laneCell lanePt)

open Tile.Construction.Intake.LaneExtra (keyPos)

/-- **The handoff cells of edge `e`**: both Q6SER read guards of every column
of the native word (`L = wordLengthR5 n`), at the receiving end of `e`. -/
def handOwn (n : ℕ) (e : Edge) : Set Cell :=
  Tile.Construction.Model.ServiceSeam.guardCells n e (Tile.Construction.Model.Scale.wordLengthR5 n)

/-- **The deep lane cells of `c`**: every lane-box cell at chain height `≥ 9`
(receiver depth `≥ 123`) placed at the receiving end of an incoming edge. -/
def deepLane (n : ℕ) (c : Macro) : Set Cell :=
  {p | ∃ e : Edge, destination e = c ∧ ∃ q : Position 3,
    Tile.Construction.Chain.RegionOwned.InLaneBox n (Tile.Construction.Model.PayloadScale.r5C n)
        (Tile.Construction.Model.Scale.heightR5 n) q ∧ 9 ≤ q 1 ∧
      p = laneCell n e q}

/-- **The chain lane cells of `c`**: every cell of the receiver's chain schedule
`chainIdx (r5C n) (r5M n)` placed at the receiving end of an incoming edge. -/
def chainLane (n : ℕ) (c : Macro) : Set Cell :=
  {p | ∃ e : Edge, destination e = c ∧
    ∃ x ∈ chainIdx (Tile.Construction.Model.PayloadScale.r5C n)
        (Tile.Construction.Model.PayloadScale.r5M n), p = laneCell n e (keyPos x.1)}

/-- The receiver-family cells of `c`. -/
def recvOwn (n : ℕ) (c : Macro) : Set Cell := deepLane n c ∪ chainLane n c

end Tile.Construction.Native.Writers


