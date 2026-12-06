-- Prove2me | Definitions.hex_7f.hex_3e.Def_Tile_Construction_Orientation_OrientationCertificate
-- name    : Tile_Construction_Orientation_OrientationCertificate
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-27T15:53:54.452277+00:00
-- url     : https://prove2.me/theorems/7f3e7ca6-263f-4a27-9184-bcc138911dfa
-- title:
--   Tile.Construction.Orientation.OrientationCertificate
-- statement:
--   Orientation cone: the sum of the landed blocks.
--
--   Definition layer of module `Tile.Construction.Orientation.OrientationCertificate` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/OrientationCertificate.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_e7.hex_d1.Def_Tile_Construction_Orientation_RaceRet
import Definitions.hex_16.hex_2e.Def_Tile_Construction_Orientation_Probe
import Definitions.hex_fd.hex_c4.Def_Tile_Construction_Orientation_DepositBlock_grp
import Definitions.hex_85.hex_26.Def_Tile_Construction_Orientation_Origin
import Definitions.hex_32.hex_7f.Def_Tile_Construction_Orientation_Fup
import Definitions.hex_71.hex_1c.Def_Tile_Construction_Orientation_Tdn
import Definitions.hex_49.hex_c6.Def_Tile_Construction_Orientation_Fan
import Definitions.hex_d5.hex_52.Def_Tile_Construction_Orientation_Keyed

set_option autoImplicit false

namespace Tile.Construction.Orientation.OrientationCertificate

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock ordinaryHead)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- The cone sources: the sum of the landed blocks. -/
inductive Src where
  | odd (s : Tile.Construction.Orientation.OddCore.Src)
  | raceRet (s : Tile.Construction.Orientation.RaceRet.Src)
  | fup (s : Tile.Construction.Orientation.Fup.Src)
  | head (s : Tile.Construction.Orientation.Head.Src)
  | even (s : Tile.Construction.Orientation.EvenSplice.Src)
  | delay (s : Tile.Construction.Orientation.DelayRetained.Src)
  | origin (s : Tile.Construction.Orientation.Origin.Src)
  | probe (s : Tile.Construction.Orientation.Probe.Src)
  | gateSelect (s : Tile.Construction.Orientation.GateSelect.Src)
  | fan (s : Tile.Construction.Orientation.Fan.Src)
  | keyed (s : Tile.Construction.Orientation.Keyed.Src)
  | tdn (s : Tile.Construction.Orientation.Tdn.Src)
  | tdm (s : Tile.Construction.Orientation.Tdm.Src)
  | delayFull (s : Tile.Construction.Orientation.Delay.Src)
  | lft (s : Tile.Construction.Orientation.Lft.Src)

/-- The physical tile of a source. -/
noncomputable def tileRaw : Src → PhysicalTile 3 String
  | .odd s => Tile.Construction.Orientation.OddCore.tileRaw s
  | .raceRet s => Tile.Construction.Orientation.RaceRet.tileRaw s
  | .fup s => Tile.Construction.Orientation.Fup.tileRaw s
  | .head s => Tile.Construction.Orientation.Head.tileRaw s
  | .even s => Tile.Construction.Orientation.EvenSplice.tileRaw s
  | .delay s => Tile.Construction.Orientation.DelayRetained.tileRaw s
  | .origin s => Tile.Construction.Orientation.Origin.tileRaw s
  | .probe s => Tile.Construction.Orientation.Probe.tileRaw s
  | .gateSelect s => Tile.Construction.Orientation.GateSelect.tileRaw s
  | .fan s => Tile.Construction.Orientation.Fan.tileRaw s
  | .keyed s => Tile.Construction.Orientation.Keyed.tileRaw s
  | .tdn s => Tile.Construction.Orientation.Tdn.tileRaw s
  | .tdm s => Tile.Construction.Orientation.Tdm.tileRaw s
  | .delayFull s => Tile.Construction.Orientation.Delay.tileRaw s
  | .lft s => Tile.Construction.Orientation.Lft.tileRaw s

/-- The designated input face of a source. -/
noncomputable def input : Src → Direction 3
  | .odd s => Tile.Construction.Orientation.OddCore.input s
  | .raceRet s => Tile.Construction.Orientation.RaceRet.input s
  | .fup s => Tile.Construction.Orientation.Fup.input s
  | .head s => Tile.Construction.Orientation.Head.input s
  | .even s => Tile.Construction.Orientation.EvenSplice.input s
  | .delay s => Tile.Construction.Orientation.DelayRetained.input s
  | .origin s => Tile.Construction.Orientation.Origin.input s
  | .probe s => Tile.Construction.Orientation.Probe.input s
  | .gateSelect s => Tile.Construction.Orientation.GateSelect.input s
  | .fan s => Tile.Construction.Orientation.Fan.input s
  | .keyed s => Tile.Construction.Orientation.Keyed.input s
  | .tdn s => Tile.Construction.Orientation.Tdn.input s
  | .tdm s => Tile.Construction.Orientation.Tdm.input s
  | .delayFull s => Tile.Construction.Orientation.Delay.input s
  | .lft s => Tile.Construction.Orientation.Lft.input s

/-- The `ConeLaw` clause of one source of the sum. -/
def SumCase (s : Src) : Prop :=
  ∀ (u : PhysicalTile 3 String) (e : Direction 3), u ∈ starInventory.stock →
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw (tileRaw s) u e →
      e = input s ∨ ∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s'

end Tile.Construction.Orientation.OrientationCertificate


