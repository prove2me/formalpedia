-- Prove2me | Definitions.hex_fd.hex_c4.Def_Tile_Construction_Orientation_DepositBlock_grp
-- name    : Tile_Construction_Orientation_DepositBlock_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-27T15:48:22.667624+00:00
-- url     : https://prove2.me/theorems/fdc46e8c-4b4a-4b92-955a-67bf35ca0cc6
-- title:
--   Orientation.DepositBlock and 5 more modules
-- statement:
--   Definition layer of 6 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Orientation.GateSelect`, `Tile.Construction.Orientation.SelectFibre`, `Tile.Construction.Orientation.GateContacts`, `Tile.Construction.Orientation.SelectHeader`, `Tile.Construction.Orientation.Delay`, `Tile.Construction.Orientation.DepositBlock`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded). It imports the statement(s) of `Tile_Construction_Orientation_GateContacts_header_nonblank`, `Tile_Construction_Orientation_GateContacts_header_member_star`, `Tile_Construction_Orientation_SelectHeader_next_member_U5`, `Tile_Construction_Orientation_DelayRetained_star_mem`, `Tile_Construction_Orientation_SelectHeader_next_nonblank`, `Tile_Construction_Orientation_SelectHeader_next_member_star`, which must be Proved before it is published.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/GateSelect.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/SelectFibre.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/GateContacts.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/SelectHeader.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/Delay.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/DepositBlock.lean

import Definitions.hex_9d.hex_db.Def_Tile_Construction_Orientation_Deposit
import Definitions.hex_c3.hex_1b.Def_Tile_Construction_Orientation_Tdm
import Theorems.hex_d1.hex_01.Thm_Tile_Construction_Orientation_GateContacts_header_nonblank
import Theorems.hex_37.hex_3b.Thm_Tile_Construction_Orientation_GateContacts_header_member_star
import Theorems.hex_a6.hex_41.Thm_Tile_Construction_Orientation_SelectHeader_next_member_U5
import Theorems.hex_d3.hex_b9.Thm_Tile_Construction_Orientation_DelayRetained_star_mem
import Theorems.hex_21.hex_f4.Thm_Tile_Construction_Orientation_SelectHeader_next_nonblank
import Theorems.hex_b7.hex_01.Thm_Tile_Construction_Orientation_SelectHeader_next_member_star

-- source: Tile.Construction.Orientation.GateSelect
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.GateSelect

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Select.Select (Slot Label)

open Tile.Construction.Labels.SelExhaustion (tab σk σk_symm)

open Tile.Construction.Family.SelectKeyedRoute (Index Role Port Key sourceFaces incoming outgoing xp xm yp ym zp zm)

open Tile.Construction.Orientation.SelectOccurrence (EvenOccurrence Occurrence)

open Tile.Construction.Orientation.SelectKeyedFibre (renderKeyed)

open Tile.Construction.Orientation.SelectKeyedRoles (inputPort)

open Tile.Construction.Return.KeyedFibre (keyedLabel)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Select.Select.Data.stock Tile.Construction.Select.Select.Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N

def nextOccurrence (k : Fin 4) : EvenOccurrence k where
  row := (tab k).base.data.rowOf (tab k).selS false false
  row_mem := (tab k).base.wf.rowOf_mem
    (tab k).selS (tab k).selS.isLt false false
  index := 1
  slot := (pos 0 1 1, Tile.Construction.Orientation.SelectHeader.lnKind,
    Tile.Construction.Select.Select.Mode.plain)
  slot_at := by
    change ((tab k).base.data.slots false
      ((tab k).base.data.pick (tab k).selS false false).1)[1]? = _
    obtain ⟨rest, hs⟩ := Tile.Construction.Orientation.SelectHeader.slots_prefix k
      ((tab k).base.data.pick (tab k).selS false false).1
    rw [hs]
    rfl

/-- The added block includes all even occurrences, not merely reachable ones.
    Its keyed subcarrier is even, exactly as emitted by these extras. -/
inductive Src where
  | gate (s : Tile.Construction.Orientation.Retention.Source)
  | header (turn : Fin 4)
  | station (k : Fin 4) (o : EvenOccurrence k)
  | extra (k : Fin 4) (key : Key)
  | keyed (k : Fin 4) (key : Key) (r : Role)

def tileRaw : Src → PhysicalTile 3 String
  | .gate s => Tile.Construction.Orientation.Retention.sourcePhysical s
  | .header turn => Tile.Construction.Orientation.GateContacts.header turn
  | .station _ o => o.tile
  | .extra k key => Tile.Construction.Orientation.SelectExtras.tile k key
  | .keyed k key r => renderKeyed k ⟨false, key, r⟩

def input : Src → Direction 3
  | .gate s => Tile.Construction.Orientation.Retention.sourcePred s
  | .header _ => zm
  | .station _ o => o.pred
  | .extra k _ => Tile.Construction.Orientation.SelectExtras.pred k
  | .keyed k key r => Tile.Construction.Orientation.SelectKeyedRoles.pred k ⟨false, key, r⟩

/-- Genuine local closure, with a source child of this block. -/
def Case (s : Src) : Prop :=
  ∀ (u : PhysicalTile 3 String) (e : Direction 3), u ∈ starInventory.stock →
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw (tileRaw s) u e →
      e = input s ∨ ∃ child : Src, tileRaw child = u ∧ e.opposite = input child

end

end Tile.Construction.Orientation.GateSelect



end

-- source: Tile.Construction.Orientation.SelectFibre
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectFibre

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Passes.Choice

open Tile.Construction.Native.SelectClassifier Tile.Construction.Labels.SelExhaustion

open Tile.Construction.Select.CertNative

open Tile.Construction.Orientation.SelectHeader

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N

/-- Auxiliary temperature-one system: only its exact U5 tile set is used. -/
def reference : System 3 String :=
  Tile.Construction.Travel.TdnJ.oneTileSystem Tile.Construction.Platform.TileNumbering.glue
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock
    (nextTile 0) (next_member_U5 0)

end Tile.Construction.Orientation.SelectFibre



end

-- source: Tile.Construction.Orientation.GateContacts
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.GateContacts

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.Construction.Orientation.Projection

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Platform.Construction.simulator

/-- A concrete source role for the installed child, with its actual input.
Its outgoing-contact theorem is deliberately not included here. -/
noncomputable def childRole (turn : Fin 4) :
    Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile :=
  ⟨header turn, (mem_nonblankStock_iff _).mpr
    ⟨header_member_star turn, header_nonblank turn⟩⟩

end Tile.Construction.Orientation.GateContacts



end

-- source: Tile.Construction.Orientation.SelectHeader
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectHeader

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Passes.Choice

open Tile.Construction.Native.SelectClassifier Tile.Construction.Labels.SelExhaustion

open Tile.Construction.Select.CertNative

open Tile.Construction.Orientation.Projection

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Platform.Construction.simulator

noncomputable def nextRole (k : Fin 4) :
    Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile :=
  ⟨nextTile k, (mem_nonblankStock_iff _).mpr
    ⟨next_member_star k, next_nonblank k⟩⟩

end Tile.Construction.Orientation.SelectHeader



end

-- source: Tile.Construction.Orientation.Delay
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Delay

noncomputable section

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.PrefixReceivers Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.HeadGeometry

open Tile.Construction.Passes.Delay.Stage.J (refDly)

open Tile.Construction.Passes.Delay.DepositFBoundary (dlyRenderedTile)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

abbrev NativeSrc :=
  Tile.Construction.Passes.Delay.Station.StationIndex ⊕
      Tile.Construction.Passes.Delay.StructuralRouteRoles.RouteIndex

def nativeTile : NativeSrc → PhysicalTile 3 Label
  | .inl i => Tile.Construction.Passes.Delay.Station.stationTile i
  | .inr i => roleTile i.1.1 i.1.2.1 (keyOf i.1.2.2.val) i.2

abbrev stationList (μ : Mode) (p : Parity) (s : DState) (b : Bool) :=
  Tile.Construction.Passes.Delay.Station.stationPiece μ p s b

def stationPrior (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (stationList μ p s b).length) : Position 3 :=
  if h : i.val = 0 then pos (-1) 1 0
  else ((stationList μ p s b)[i.val - 1]'(by have := i.isLt; omega)).1

def stationInput (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (stationList μ p s b).length) : Direction 3 :=
  Tile.Construction.Select.Select.routeDirection ((stationList μ p s b)[i.val]'i.isLt).1
    (stationPrior μ p s b i)

def routeInput (k : DKey) : Role k → Direction 3
  | .prefix i => prefixIncoming k i
  | .tailFork _ => xp
  | .lowerFirst _ i => lowerIncoming true i
  | .lowerMiddle _ i => lowerIncoming false i
  | .west _ _ => xp
  | .middleFork _ => xp
  | .head _ i => headIncoming i

def nativeInput : NativeSrc → Direction 3
  | .inl i => stationInput i.1.1 i.1.2.1 i.1.2.2.1 i.1.2.2.2 i.2
  | .inr i => routeInput (keyOf i.1.2.2.val) i.2

theorem station_length_ge_eight (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    8 ≤ (stationList μ p s b).length := by
  simp only [stationList, Tile.Construction.Passes.Delay.Station.stationPiece,
    Tile.Construction.Passes.Delay.Station.nativeStationPiece,
        Tile.Construction.Passes.Delay.Reader.readerPiece,
    List.length_append, List.length_map, List.length_cons, List.length_nil]
  omega

def lu_index (μ : Mode) (p : Parity) (s : DState) :
    Tile.Construction.Passes.Delay.Station.StationIndex :=
  ⟨(μ,p,s,false),⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 8)
    (station_length_ge_eight μ p s false)⟩⟩

namespace StationSupport

open Tile.Construction.Passes.Delay.Reader Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Guide Tile.Construction.Passes.Delay.PassRouteRun

open Tile.Construction.Passes.Delay.StoreRun

open Tile.Construction.Passes.Delay.DepositRepairStock (PortCover)

end StationSupport

namespace StationSupport

open Tile.Construction.Passes.Delay.Reader Tile.Construction.Passes.Delay.Station

end StationSupport

def branchStationIndex (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    Tile.Construction.Passes.Delay.Station.StationIndex :=
  ⟨(μ,p,s,b), ⟨5, Nat.lt_of_lt_of_le (by decide : 5 < 8)
    (station_length_ge_eight μ p s b)⟩⟩

abbrev rot (j : Fin 4) := (Tile.Construction.Family.FrameAction.standard String).rotDir j

def NativeReceiver (j : Fin 4) (u : PhysicalTile 3 String)
    (d : Direction 3) : Prop :=
  ∃ a : NativeSrc, dlyRenderedTile j (nativeTile a) = u ∧
    nativeInput a = d.opposite

def Retained : Label → Prop
  | .west _ => True
  | .route _ _ _ (.lowerStart _) | .route _ _ _ .upperStart
  | .route _ _ _ (.lowerEdge _ _) | .route _ _ _ (.headEdge _) => True
  | _ => False

def lowerRole (k : DKey)
    (h : Tile.Construction.Passes.Delay.West.continuing k = true) (first : Bool)
    (i : Fin (lowerPoints 31 0 first).length) : Role k :=
  match first with
  | true => .lowerFirst h i
  | false => .lowerMiddle h i

namespace DecisionFork

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.Construction.Passes.Delay.DepositFBoundary

def ForkCase (mu : Mode) (p : Parity) (q : DState) (j : Fin 4)
    (u : PhysicalTile 3 String) (e : Direction 3) : Prop :=
  e = rot j xm ∨
  (u = dlyRenderedTile j (Tile.Construction.Passes.Delay.Driver.luTile mu p q) ∧
    e.opposite = zm) ∨
  (∃ phase : Nat, keyOf q = .idle phase ∧
    u = dlyRenderedTile j (Tile.Construction.Passes.Delay.Driver.headTile mu p q) ∧
    e.opposite = rot j ym) ∨
  ∃ a : Tile.Construction.Passes.Delay.DepositRepairStock.Params,
    a.1 = mu ∧ a.2.1 = p ∧ a.2.2.val = q ∧
    u = newTile a j (Tile.Construction.Passes.Delay.DepositRepairInternal.firstIndex a) ∧
    e.opposite = rot j ym

end DecisionFork

namespace Travel

open Tile.Construction.Passes.Delay.DepositTravelBoundary

open Tile.Construction.Travel.TrvStationOrient (strTile)

open Tile.Construction.Passes.Lift.Lift1J (Ent readerTileL)

open Tile.Construction.Travel.J (entsT)

open Tile.Construction.Travel.TrvControl (written)

def TRVChild (u : PhysicalTile 3 String) (e : Direction 3) : Prop :=
  ∃ (j : Fin 4) (mu : Mode) (p : Parity) (b : Bool) (en : Ent),
    en ∈ entsT p b (written (Tile.Construction.Travel.TrvControl.initial (travelMode mu)) b) ∧
    Tile.Construction.Frames.Frozen.tile j
      (strTile p (Tile.Construction.Travel.TrvControl.initial (travelMode mu)) b en) = u ∧
    e.opposite = Tile.Construction.Travel.TrvStationOrient.rot j en.ind

def lnEntry : Ent := ⟨(0, 1, 1), readerTileL false .ln, xm⟩

end Travel

/-- The installed-star membership of a rendered native occurrence. -/
def InStar (j : Fin 4) (a : NativeSrc) : Prop :=
  dlyRenderedTile j (nativeTile a) ∈ starInventory.stock

/-- Every original installed native role is retained, including aliases.
The second constructor preserves the old retained block's first TRV LU.
The native index is bundled with its installed-star witness. -/
inductive Src where
  | native (j : Fin 4) (p : { a : NativeSrc // InStar j a })
  | travelLU (j : Fin 4) (μ : Mode) (p : Parity)

def tileRaw : Src → PhysicalTile 3 String
  | .native j p => dlyRenderedTile j (nativeTile p.1)
  | .travelLU j μ p => Tile.Construction.Passes.Delay.DepositTravelBoundary.renderedLU j μ p

def input : Src → Direction 3
  | .native j p => rot j (nativeInput p.1)
  | .travelLU _ _ _ => zm

/-- The exact first repaired deposit tile and its original input. -/
def NChild (u : PhysicalTile 3 String) (e : Direction 3) : Prop :=
  ∃ (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params) (j : Fin 4),
    Tile.Construction.Passes.Delay.DepositRepairStock.newTile a j
        (Tile.Construction.Passes.Delay.DepositRepairInternal.firstIndex a) = u ∧
    e.opposite = rot j
      (Tile.Construction.Passes.Delay.DepositRepairStock.newInputFace a
          (Tile.Construction.Passes.Delay.DepositRepairInternal.firstIndex a))

/-- An actual entry of the initial-H TRV station, with its original input. -/
abbrev TRVChild := Travel.TRVChild

/-- The installed TDM station component, as its own committed source carrier. This alternative
is not emitted by a native DELAY face:
`Tile.Construction.Passes.Tdm.RouteRegistration.raw_tdm_terminal_delay_node` proves that the cited
TDM terminal boundary is *incoming* to DELAY, so no native DELAY branch selects it. It is retained
because the TDM block already exports a source carrier. -/
def TDMChild (u : PhysicalTile 3 String) (e : Direction 3) : Prop :=
  ∃ s' : Tile.Construction.Orientation.Tdm.Src,
    Tile.Construction.Orientation.Tdm.tileRaw s' = u ∧ e.opposite =
        Tile.Construction.Orientation.Tdm.input s'

def Case (s : Src) : Prop :=
  ∀ (u : PhysicalTile 3 String) (e : Direction 3), u ∈ starInventory.stock →
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw (tileRaw s) u e →
      e = input s ∨
      (∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s') ∨
      NChild u e ∨ TRVChild u e ∨ TDMChild u e

theorem continuing_live (k : DKey)
    (hk : Tile.Construction.Passes.Delay.West.continuing k = true) : k.live = true := by
  cases k with
  | idle phase => rfl
  | deposit phase bit first final => rfl
  | dormant => simp [Tile.Construction.Passes.Delay.West.continuing] at hk

/-- Conservative extension of all three original retained-source constructors. -/
def ofRetained : Tile.Construction.Orientation.DelayRetained.Src → Src
  | .idle μ p a j =>
      .native j ⟨
        .inr ⟨(μ,p,⟨a.val,Tile.Construction.Orientation.DelayIdleTerminal.idle_live a⟩),
          .prefix (Tile.Construction.Orientation.DelayIdleTerminal.lastIndex a)⟩,
        Tile.Construction.Orientation.DelayRetained.star_mem (.idle μ p a j)⟩
  | .tailFork μ p s hs j =>
      .native j ⟨
        .inr ⟨(μ,p,⟨s,continuing_live (keyOf s) hs⟩),.tailFork hs⟩,
        Tile.Construction.Orientation.DelayRetained.star_mem (.tailFork μ p s hs j)⟩
  | .travelLU j μ p => .travelLU j μ p

end

end Tile.Construction.Orientation.Delay



end

-- source: Tile.Construction.Orientation.DepositBlock
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.DepositBlock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock starInventory E N
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Platform.Construction.simulator

/-- Every source is an actual inserted N generator occurrence. -/
structure Src where
  a : Tile.Construction.Passes.Delay.DepositRepairStock.Params
  turn : Fin 4
  i : Fin (Tile.Construction.Passes.Delay.DepositRepairStock.newPoints a).length

def tileRaw (s : Src) : PhysicalTile 3 String :=
  Tile.Construction.Passes.Delay.DepositRepairStock.newTile s.a s.turn s.i

def input (s : Src) : Direction 3 :=
  Tile.Construction.Orientation.Deposit.input s.a s.turn s.i

/-- The exact block clause: input, an inserted-N child, or a full-DELAY child. -/
def Case (s : Src) : Prop :=
  ∀ (u : PhysicalTile 3 String) (e : Direction 3),
    u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock →
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw (tileRaw s) u e →
      e = input s ∨
      (∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s') ∨
      (∃ s' : Tile.Construction.Orientation.Delay.Src,
        Tile.Construction.Orientation.Delay.tileRaw s' = u ∧
        e.opposite = Tile.Construction.Orientation.Delay.input s')

end Tile.Construction.Orientation.DepositBlock



end


