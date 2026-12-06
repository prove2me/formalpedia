-- Prove2me | Definitions.hex_88.hex_3a.Def_Tile_Construction_Orientation_Oddsel
-- name    : Tile_Construction_Orientation_Oddsel
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-27T23:41:44.40967+00:00
-- url     : https://prove2.me/theorems/883ae000-83e4-52c1-a16e-69e23493a09c
-- title:
--   Tile.Construction.Orientation.Oddsel
-- statement:
--   Orientation cone: the original odd SELECT stations and elbow.
--
--   Definition layer of module `Tile.Construction.Orientation.Oddsel` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim. It imports the statement(s) of `Tile_Construction_Orientation_Oddsel_Transport_slot_length`, `Tile_Construction_Odd_CbpRegistration_Elbow_stock_image`, which must be Proved before it is published.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/Oddsel.lean

import Definitions.hex_6d.hex_12.Def_Tile_Construction_Orientation_OddselEarly
import Theorems.hex_c8.hex_48.Thm_Tile_Construction_Orientation_Oddsel_Transport_slot_length
import Theorems.hex_aa.hex_c1.Thm_Tile_Construction_Odd_CbpRegistration_Elbow_stock_image
import Definitions.hex_d5.hex_52.Def_Tile_Construction_Orientation_Keyed

set_option autoImplicit false

namespace Tile.Construction.Orientation.Oddsel

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select

open Tile.Construction.Select.Select.Data (occList)

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Labels.SelExhaustion (σk)

open Tile.Construction.Orientation.SelectOccurrence (Occurrence)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Select.Select.Data.stock Tile.Construction.Select.Select.Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N

noncomputable section

namespace Transport

open Tile.Construction.Odd.CbpRegistration.Elbow

open Tile.Construction.Passes.Cbp.StationLinks

/-- The index of an old occurrence is a slot index of the elbow data. -/
theorem mapOcc_index_lt {k : Fin 4} (o : OldOccurrence k) :
    o.index < ((Tile.Construction.Family.Select.oddData k).elbow.slots o.row.b
        o.row.bp).length := by
  rw [slot_length k o.row o.row_mem]
  exact o.index_lt

def mapOcc {k : Fin 4} (o : OldOccurrence k) : OddOccurrence k :=
  ⟨o.row, mapOcc_row_mem o, o.index,
    ((Tile.Construction.Family.Select.oddData k).elbow.slots o.row.b
        o.row.bp)[o.index]'(mapOcc_index_lt o),
    List.getElem?_eq_getElem (mapOcc_index_lt o)⟩

def unmapOcc {k : Fin 4} (o : OddOccurrence k) : OldOccurrence k := by
  have hr : o.row ∈ (Tile.Construction.Family.Select.oddData k).rows := by
    have h := o.row_mem
    rw [Tile.Construction.Passes.Cbp.Elbow.rows_elbow] at h
    exact h
  have hi : o.index < ((Tile.Construction.Family.Select.oddData k).slots o.row.b
      o.row.bp).length := by
    rw [← slot_length k o.row hr]
    exact o.index_lt
  exact ⟨o.row, hr, o.index,
    ((Tile.Construction.Family.Select.oddData k).slots o.row.b o.row.bp)[o.index]'hi,
    List.getElem?_eq_getElem hi⟩

end Transport

namespace OddOccurrence

variable {k : Fin 4}

def tile (o : OddOccurrence k) : PhysicalTile 3 String :=
  renderSelect k true o.sourceTile

def pred (o : OddOccurrence k) : Direction 3 :=
  σk k o.sourcePred

end OddOccurrence

namespace OddSupport

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select

def occupiedFaces (κ : Kind) : List (Direction 3) :=
  [xm, xp, ym, yp, zm, zp].filter fun d => (κ.face d).isSome

def readerSlot : Slot := (pos 2 1 0, BF0o.k4, Mode.plain)

def forkSlot : Slot := (pos 31 1 0, BF0o.k132, Mode.plain)

end OddSupport

namespace OldReceiver

def system (k : Fin 4) : System 3 Label :=
  Tile.Construction.Labels.SelExhaustion.srcSys (Tile.Construction.Align.Chain.oddTable k)

def nextCheck (D : Data) (b bp : Bool) (x y : Slot) : Bool :=
  match y.2.2 with
  | Mode.plain =>
      D.uniqueB (routeDirection x.1 y.1) x.2.1 y.2.1 ||
      D.uniqueRowB b bp (routeDirection x.1 y.1) x.2.1 y.2.1
  | Mode.choice => D.choiceB b (routeDirection x.1 y.1) x.2.1

def choiceCut (b : Bool) : Nat := if b then 5 else 8

def choicePos (b : Bool) : Position 3 :=
  if b then pos 2 2 0 else pos 0 (-1) 0

def beforeChoice (b : Bool) : Slot :=
  if b then (pos 2 1 0, BF0o.k4, Mode.plain)
  else (pos 1 (-1) 0, BF0o.k7, Mode.plain)

def choiceSlot (k : Fin 4) (b bp : Bool) : Slot :=
  (choicePos b, (Tile.Construction.Family.Select.oddData k).choiceKind b bp, Mode.choice)

theorem choice_at (k : Fin 4) (b bp : Bool) :
    ((Tile.Construction.Family.Select.oddData k).slots b bp)[choiceCut b]? =
      some (choiceSlot k b bp) := by
  fin_cases k <;> cases b <;> cases bp <;> rfl

def choiceOccurrence (k : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData k).rows) : OldOccurrence k where
  row := r
  row_mem := hr
  index := choiceCut r.b
  slot := choiceSlot k r.b r.bp
  slot_at := choice_at k r.b r.bp

end OldReceiver

namespace OldReceiver

end OldReceiver

namespace OldReceiver

end OldReceiver

namespace OddHead

open Tile.Construction.Orientation.SelectOddExtras (sourceHead sourceBlank)

open Tile.Construction.Family.SelectKeyedRoute (Key)

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Labels.SelExhaustion (σk σk_symm)

open Tile.Construction.Orientation.SelectKeyedFibre (renderKeyed)

open Tile.Construction.Orientation.Projection

open Tile.Construction.Passes.Delay.DepositRepairStock (PortCover)

def tile (k : Fin 4) (key : Key) : PhysicalTile 3 String :=
  renderSelect k true (sourceHead key)

def pred (k : Fin 4) : Direction 3 := σk k Tile.Construction.Select.Select.ym

def output (k : Fin 4) : Direction 3 := σk k Tile.Construction.Select.Select.zp

def inputLabel (k : Fin 4) (key : Key) : String :=
  Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k)
    (Tile.Construction.Family.SelectSpelling.spell k
      (true, (42, [Tile.Construction.Orientation.SelectExtras.keyCode key])))

def outputLabel (k : Fin 4) (key : Key) : String :=
  Tile.Construction.Return.KeyedFibre.keyedLabel k true key (.tailEdge 0)

end OddHead

/-- Every original odd occurrence and every nonblank original odd extra. -/
inductive Src where
  | station (k : Fin 4) (o : OddOccurrence k)
  | head (k : Fin 4) (key : Tile.Construction.Family.SelectKeyedRoute.Key)

def tileRaw : Src → PhysicalTile 3 String
  | .station _ o => o.tile
  | .head k key => OddHead.tile k key

def input : Src → Direction 3
  | .station _ o => o.pred
  | .head k _ => OddHead.pred k

/-- The sole external child is an actual source of the installed keyed block. -/
def KeyedChild (u : PhysicalTile 3 String) (e : Direction 3) : Prop :=
  ∃ child : Tile.Construction.Orientation.Keyed.Src,
    Tile.Construction.Orientation.Keyed.tileRaw child = u ∧
      e.opposite = Tile.Construction.Orientation.Keyed.input child

def Case (s : Src) : Prop :=
  ∀ (u : PhysicalTile 3 String) (e : Direction 3), u ∈ starInventory.stock →
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw (tileRaw s) u e →
      e = input s ∨
        (∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s') ∨
        KeyedChild u e

end

end Tile.Construction.Orientation.Oddsel


