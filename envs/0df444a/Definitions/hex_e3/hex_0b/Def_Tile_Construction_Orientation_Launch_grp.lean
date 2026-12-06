-- Prove2me | Definitions.hex_e3.hex_0b.Def_Tile_Construction_Orientation_Launch_grp
-- name    : Tile_Construction_Orientation_Launch_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-28T02:58:38.658774+00:00
-- url     : https://prove2.me/theorems/e30bc09c-aad6-409c-bb56-c4f62e4f8b89
-- title:
--   Orientation.Launch and 2 more modules
-- statement:
--   Definition layer of 3 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Orientation.FanBf`, `Tile.Construction.Orientation.Closure`, `Tile.Construction.Orientation.Launch`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded). It imports the statement(s) of `Tile_Construction_Passes_Cbp_StationLinks_odd_wf`, which must be Proved before it is published.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/FanBf.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/Closure.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/Launch.lean

import Definitions.hex_88.hex_3a.Def_Tile_Construction_Orientation_Oddsel
import Definitions.hex_72.hex_cf.Def_Tile_Construction_Orientation_Trv
import Definitions.hex_7f.hex_3e.Def_Tile_Construction_Orientation_OrientationCertificate
import Definitions.hex_64.hex_5c.Def_Tile_Construction_Orientation_KeyedChildren
import Definitions.hex_b9.hex_b8.Def_Tile_Construction_Head_EvenHeadInstalled
import Definitions.hex_40.hex_3a.Def_Tile_Construction_Orientation_OriginGate
import Definitions.hex_94.hex_15.Def_Tile_Construction_Return_OrderedMerge_grp

-- source: Tile.Construction.Orientation.FanBf
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Orientation.FanBf

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Select.Select hiding zp zm

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Orientation.SelectOccurrence (Occurrence EvenOccurrence)

open Tile.Construction.Orientation.Oddsel (OddOccurrence)

open Tile.Construction.Labels.SelExhaustion (tab σk)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem even_one_lt (side : Fin 4) :
    1 < (tab side).base.data.n := by
  rw [Tile.Construction.Orientation.CertSelNativeProved.tab_data]
  have h := Tile.Construction.Select.SeamReification.evenData_three side
  omega

/-- Only the four original state-count fields are exposed. -/
theorem odd_one_lt (side : Fin 4) :
    1 < (Tile.Construction.Family.Select.oddData side).n := by
  fin_cases side <;> exact (show 1 < 2904 by decide)

def evenOutOccurrence (side : Fin 4) : EvenOccurrence side where
  row := (tab side).base.data.rowOf 1 false false
  row_mem := (tab side).base.wf.rowOf_mem 1 (even_one_lt side) false false
  index := 0
  slot := (Tile.Construction.Select.Select.pos (-1) 1 1,
    (tab side).base.data.luKind, Mode.plain)
  slot_at := by
    change ((tab side).base.data.slots false
      ((tab side).base.data.pick 1 false false).1)[0]? =
        some (Tile.Construction.Select.Select.pos (-1) 1 1,
          (tab side).base.data.luKind, Mode.plain)
    have h := (tab side).base.wf.head false
      ((tab side).base.data.pick 1 false false).1
    rw [List.head?_eq_getElem?] at h
    exact h

def oddOutOccurrence (side : Fin 4) : OddOccurrence side where
  row := (Tile.Construction.Family.Select.oddData side).rowOf 1 false false
  row_mem := by
    rw [Tile.Construction.Passes.Cbp.Elbow.rows_elbow]
    exact (Tile.Construction.Passes.Cbp.StationLinks.odd_wf side).rowOf_mem 1
      (odd_one_lt side) false false
  index := 0
  slot := (Tile.Construction.Select.Select.pos (-1) 1 1,
    (Tile.Construction.Family.Select.oddData side).luKind, Mode.plain)
  slot_at := by
    change ((Tile.Construction.Family.Select.oddData side).elbow.slots false
      ((Tile.Construction.Family.Select.oddData side).pick 1 false false).1)[0]? =
        some (Tile.Construction.Select.Select.pos (-1) 1 1,
          (Tile.Construction.Family.Select.oddData side).luKind, Mode.plain)
    have h := Tile.Construction.Return.KeyedReturnLinks.slots_head side true false
      ((Tile.Construction.Family.Select.oddData side).pick 1 false false).1
    dsimp only [Tile.Construction.Passes.Out.OutgoingSource.cbpData] at h
    change ((Tile.Construction.Family.Select.oddData side).elbow.slots false
      ((Tile.Construction.Family.Select.oddData side).pick 1 false false).1).head? =
        some (Tile.Construction.Select.Select.pos (-1) 1 1,
          (Tile.Construction.Family.Select.oddData side).luKind, Mode.plain) at h
    rw [List.head?_eq_getElem?] at h
    exact h

end Tile.Construction.Orientation.FanBf



end

end

-- source: Tile.Construction.Orientation.Closure
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Closure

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

/-- The extended cone sources. -/
inductive Src where
  | base (s : Tile.Construction.Orientation.OrientationCertificate.Src)
  | oddsel (s : Tile.Construction.Orientation.Oddsel.Src)
  | trv (s : Tile.Construction.Orientation.Trv.Src)
  | deposit (s : Tile.Construction.Orientation.DepositBlock.Src)
  | originGate (j : Fin 4)
  | q6e (s : Tile.Construction.Orientation.Prefixe.Src)

noncomputable def tileRaw : Src → PhysicalTile 3 String
  | .base s => Tile.Construction.Orientation.OrientationCertificate.tileRaw s
  | .oddsel s => Tile.Construction.Orientation.Oddsel.tileRaw s
  | .trv s => Tile.Construction.Orientation.Trv.tileRaw s
  | .deposit s => Tile.Construction.Orientation.DepositBlock.tileRaw s
  | .originGate j => Tile.Construction.Orientation.OriginGate.tile j
  | .q6e s => Tile.Construction.Orientation.Prefixe.tileRaw s

noncomputable def input : Src → Direction 3
  | .base s => Tile.Construction.Orientation.OrientationCertificate.input s
  | .oddsel s => Tile.Construction.Orientation.Oddsel.input s
  | .trv s => Tile.Construction.Orientation.Trv.input s
  | .deposit s => Tile.Construction.Orientation.DepositBlock.input s
  | .originGate j => Tile.Construction.Orientation.OriginGate.input j
  | .q6e s => Tile.Construction.Orientation.Prefixe.input s

/-- The `ConeLaw` clause of one extended source. -/
def SumCase (s : Src) : Prop :=
  ∀ (u : PhysicalTile 3 String) (e : Direction 3), u ∈ starInventory.stock →
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw (tileRaw s) u e →
      e = input s ∨ ∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s'

/-- Keyed head-50 launch children in their actual contact context. -/
def LaunchOpen : Prop :=
  ∀ (s : Tile.Construction.Orientation.Keyed.Src) (u : PhysicalTile 3 String) (e : Direction 3),
    u ∈ starInventory.stock →
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (Tile.Construction.Orientation.Keyed.tileRaw s) u e →
    e ≠ Tile.Construction.Orientation.Keyed.input s →
    Tile.Construction.Orientation.KeyedChildren.LaunchChild u e →
      ∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s'

/-- The ORIGIN gate's odd H.sel LU child is an odd SELECT source with input `zm`. -/
def GateChildOpen : Prop :=
  ∀ side : Fin 4, ∃ s : Tile.Construction.Orientation.Oddsel.Src,
    Tile.Construction.Orientation.Oddsel.tileRaw s = Tile.Construction.Orientation.OriginGate.child
        side ∧
      Tile.Construction.Orientation.Oddsel.input s = zm

/-- The even HEAD reader LN0 cell is a source with its predecessor as input. -/
def HeadLN0Open : Prop :=
  ∀ turn : Fin 4, ∃ s : Src, tileRaw s = Tile.Construction.Head.EvenHeadInstalled.receiver turn ∧
    Tile.Construction.Head.EvenHeadInstalled.receiverPred turn = input s

end Tile.Construction.Orientation.Closure



end

-- source: Tile.Construction.Orientation.Launch
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Launch

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Orientation.Closure (Src tileRaw input SumCase)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Platform.Construction.simulator
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- The original row and index-zero LU occurrence of the elbowed odd station. -/
noncomputable def oddHeaderOccurrence (k : Fin 4) (q : Nat)
    (hq : q < (Tile.Construction.Family.Select.oddData k).n) :
    Tile.Construction.Orientation.Oddsel.OddOccurrence k where
  row := (Tile.Construction.Family.Select.oddData k).rowOf q false false
  row_mem := by
    rw [Tile.Construction.Passes.Cbp.Elbow.rows_elbow]
    exact (Tile.Construction.Passes.Cbp.StationLinks.odd_wf k).rowOf_mem q hq false false
  index := 0
  slot := (Tile.Construction.Select.Select.pos (-1) 1 1,
    (Tile.Construction.Family.Select.oddData k).elbow.luKind,
        Tile.Construction.Select.Select.Mode.plain)
  slot_at := by
    rw [← List.head?_eq_getElem?]
    exact Tile.Construction.Odd.CbpRegistration.Elbow.head k _ _

end Tile.Construction.Orientation.Launch



end


