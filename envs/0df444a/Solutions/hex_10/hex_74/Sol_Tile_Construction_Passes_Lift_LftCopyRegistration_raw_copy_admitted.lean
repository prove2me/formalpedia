-- Prove2me | solution 1 for Tile.Construction.Passes.Lift.LftCopyRegistration.raw_copy_admitted
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:04:57.617415+00:00
-- url     : https://prove2.me/submissions/bd9821f3-bc03-4e9d-a8ac-89f78b4a08c3

import Definitions.hex_2a.hex_e9.Def_Tile_Construction_Passes_Lift_LftCopyRegistration
import Theorems.hex_8e.hex_49.Thm_Tile_Construction_Passes_Lift_Lift1J_allShapes
import Definitions.hex_ea.hex_4c.Def_Tile_Construction_Tower_PredCell
import Definitions.hex_c1.hex_f8.Def_Tile_Construction_Tower_BlockedOccupied
import Theorems.hex_92.hex_98.Thm_Tile_Construction_Passes_Lift_PaintLiftCopy_copyLU_zm_lift3
import Definitions.hex_c1.hex_50.Def_Tile_Construction_Passes_Tdm_RouteRegistration
import Theorems.hex_33.hex_62.Thm_Tile_Construction_Passes_Lift_LftCopyReceiver_NativeFamily_star_copy_route
import Theorems.hex_2f.hex_eb.Thm_Tile_Construction_Passes_Lift_LftCopyReceiver_NativeFamily_star_copy_station
import Theorems.hex_cc.hex_89.Thm_Tile_Construction_Passes_Lift_Lift1RouteJ_off_facts
import Definitions.hex_15.hex_6b.Def_Tile_Construction_Select_SeamLifts
import Theorems.hex_5f.hex_75.Thm_Tile_Construction_Passes_Lift_PaintLiftCopy_copy_pass_eq
import Theorems.hex_28.hex_36.Thm_Tile_Construction_Passes_Lift_LftCopyReceiver_SourceGeometry_good_routeM
import Theorems.hex_41.hex_33.Thm_Tile_Construction_Passes_Delay_DepositRepairFibres_travel_gate_fibre
import Theorems.hex_f7.hex_95.Thm_Tile_Construction_Passes_Lift_Lift1RouteJ_faces_all
import Theorems.hex_20.hex_ec.Thm_Tile_Construction_Passes_Lift_Lift1RouteJ_nodup_all
import Theorems.hex_46.hex_80.Thm_Tile_Construction_Passes_Lift_Lift1RouteJ_shearedRoute_eq
import Theorems.hex_f8.hex_b1.Thm_Tile_Construction_Passes_Lift_PaintLiftCopy_copy_pass_chain

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Geometry.Position
section

namespace Tile

namespace Geometry

/-- Successive translations add their displacement vectors. -/
theorem Position.translate_translate {d : ℕ} (u v p : Position d) :
    Position.translate u (Position.translate v p) =
      Position.translate (u + v) p := by
  ext i
  exact (add_assoc (u i) (v i) (p i)).symm

end Geometry

end Tile



end

-- source: Tile.Construction.Travel.TrvControl
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvKey

@[simp] theorem stateName_initial_D : stateName (initial .D) = .header .D := by decide

@[simp] theorem stateName_initial_T : stateName (initial .T) = .header .T := by decide

end Tile.Construction.Travel.TrvControl



end

-- source: Tile.ATAM.Advance
section

namespace Tile

namespace ATAM

variable {d : ℕ} {PortState : Type*}

/-- Stepping back along the opposite direction returns to where you were. -/
@[simp]
theorem nbr_nbr_opposite (q : Geometry.Position d) (e : Geometry.Direction d) :
    nbr (nbr q e) e.opposite = q := by
  simp only [nbr, Geometry.Position.translate, Geometry.Direction.step_opposite]
  ext i
  simp

variable {Label : Type*} [DecidableEq Label]

end ATAM

end Tile



end

-- source: Tile.ATAM.Frontier
section

namespace Tile

namespace ATAM

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

variable [DecidableEq (Geometry.Position d)]

omit [DecidableEq (Geometry.Position d)] in
theorem mem_incomingTiles {S : System d Label} {u t : TileType d (GluePort Label)}
    {e : Geometry.Direction d} :
    t ∈ incomingTiles S u e ↔
      t ∈ S.tileSet ∧ 0 < S.glue.interactionLaw.strength (t e.opposite) (u e) := by
  simp [incomingTiles]

variable [DecidableEq (TileType d (GluePort Label))]

end ATAM

end Tile



end

-- source: Tile.Checker.FiniteSingletonTraceCertificate
section

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM

open Tile.Checker.FiniteSeed

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace PortIndex

variable (index : PortIndex d Label)

end PortIndex

namespace ExactSupport

variable {S : System d Label} {st : S.State}

variable {occupied : Finset (Geometry.Position d)}

end ExactSupport

namespace KernelSnapshot

@[simp] theorem replay_nil (snapshot : KernelSnapshot d Label) :
    replay snapshot [] = snapshot := rfl

@[simp] theorem replay_cons (snapshot : KernelSnapshot d Label)
    (row : SingletonRow d Label) (rest : List (SingletonRow d Label)) :
    replay snapshot (row :: rest) = replay (advance snapshot row) rest := rfl

end KernelSnapshot

@[simp]
theorem mem_directions (direction : Geometry.Direction d) :
    direction ∈ directions d := by
  rcases direction with ⟨axis, sign⟩
  cases sign <;> simp [directions]

namespace Move

end Move

namespace CertifiedTrace

variable {S : System d Label} {start : S.State}

variable {snapshot : KernelSnapshot d Label}

variable {rows : List (SingletonRow d Label)}

end CertifiedTrace

end Tile.Checker.FiniteSingletonTrace



end

-- source: Tile.Construction.Passes.Driver
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Driver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

theorem translate_zero (p : Position d) : Position.translate 0 p = p := by
  funext i
  simp [Position.translate]

namespace Driver

variable (D : Driver d Label)

set_option linter.unusedSectionVars false

theorem translate_origin_succ (k : ℕ) (p : Position d) :
    Position.translate (D.origin (k + 1)) p =
      Position.translate (D.origin k) (Position.translate D.shift p) := by
  funext i
  simp only [origin_succ, Position.translate_apply]
  ring

@[simp] theorem stations_nil (s : D.State) : D.stations s [] = [] := rfl

@[simp] theorem stations_cons (s : D.State) (b : Bool) (w : List Bool) :
    D.stations s (b :: w) = (s, b, w) :: D.stations (D.step s b) w := rfl

/-- Every station of a row reads one symbol of the word at its own suffix. -/
theorem mem_stations (s : D.State) (w : List Bool) (t : D.State × Bool × List Bool)
    (ht : t ∈ D.stations s w) : ∃ pre, w = pre ++ t.2.1 :: t.2.2 := by
  induction w generalizing s with
  | nil => simp at ht
  | cons b w ih =>
      rw [stations_cons, List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact ⟨[], rfl⟩
      · obtain ⟨pre, hpre⟩ := ih (D.step s b) ht
        exact ⟨b :: pre, by rw [hpre]; rfl⟩

end Driver

end Tile.Construction.Passes.Driver



end

-- source: Tile.Construction.Family.Inventory
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

attribute [instance] Tile.Construction.Family.Family.fintype

namespace Family

variable {Label : Type} [DecidableEq Label]

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

theorem mem_fibre {I : Tile.Construction.Family.Inventory Label} {e : Direction 3}
    {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ I.fibre e p ↔ t ∈ I.stock ∧ t e = p :=
  Finset.mem_filter

/-- **Receivers are fibres**: in a system programmed on the inventory with positive
strengths, the tiles admitted by the face `e` of `u` carrying label `l` are exactly the
inventory's fibre at the opposite face and the same label. -/
theorem incomingTiles_eq_fibre (I : Tile.Construction.Family.Inventory Label) (S : System 3 Label)
    (hS : S.tileSet = I.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (u : PhysicalTile 3 Label) (e : Direction 3) (l : Label) (hu : u e = some l) :
    incomingTiles S u e = I.fibre e.opposite (some l) := by
  ext t
  rw [mem_incomingTiles, mem_fibre, hS, hu]
  constructor
  · rintro ⟨ht, hb⟩
    have hb' : 0 < S.glue.bond (t e.opposite) (some l) := hb
    obtain ⟨g, hg, hl, -⟩ := (GluePhysics.bond_pos_iff S.glue _ _).1 hb'
    exact ⟨ht, by rw [hg, Option.some.inj hl]⟩
  · rintro ⟨ht, he⟩
    refine ⟨ht, ?_⟩
    show 0 < S.glue.bond (t e.opposite) (some l)
    exact (GluePhysics.bond_pos_iff S.glue _ _).2 ⟨l, he, rfl, hpos l⟩

/-- A blank face admits nothing. -/
theorem incomingTiles_eq_empty (S : System 3 Label) (u : PhysicalTile 3 Label)
    (e : Direction 3) (hu : u e = none) : incomingTiles S u e = ∅ := by
  refine Finset.filter_eq_empty_iff.2 fun t _ hb => ?_
  have hb' : 0 < S.glue.bond (t e.opposite) (u e) := hb
  rw [hu] at hb'
  simp at hb'

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Family.Frames
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

namespace FrameAction

variable {Label : Type}

/-- On a frame-0 tile the standard rotation is the side tile: turned by `ρ^k`, every
label tagged `k` (`PassDriverReturnSides.sideTile`). -/
theorem standard_rotateTile_tag0 (Label₀ : Type) (k : Fin 4) (t : PhysicalTile 3 Label₀) :
    (standard Label₀).rotateTile k (GlueLift.liftTile (tag0 Label₀) t) =
      GlueLift.liftTile (fun l => (l, k))
        (Tile.ATAM.rotateTile (Tile.Construction.Native.QT.rhoPow k.val) t) := by
  have h0 : ∀ j : Fin 4, (0 : Fin 4) + j = j := by decide
  funext d
  simp only [rotateTile_apply, standard_rotDir_symm_apply, standard_rotLabel,
    GlueLift.liftTile_apply, Tile.ATAM.rotateTile, Option.map_map]
  congr 1
  funext l
  simp [tagAdd, tag0, h0]

end FrameAction

namespace Family

variable {Label : Type} [DecidableEq Label]

end Family

end Tile.Construction.Family



end

-- source: Tile.Construction.Family.OwnedFrameTurn
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFrame

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Frames.Frozen

theorem turnJ_opp (j : Fin 4) (e : Direction 3) : turnJ j e.opposite = (turnJ j e).opposite :=
  QuarterTurn.rotateDirection_opposite _ _

end Tile.Construction.Family.OwnedFrame



end

-- source: Tile.Construction.Select.Transfer
section

set_option autoImplicit false

namespace Tile.Construction.Select.TraceTable

open Tile.Construction.Select.Select

end Tile.Construction.Select.TraceTable

namespace Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

namespace Data

section WithTable

variable (D : Data) (kt : List ℕ) (ot : List (List (Bool × ℕ)))

theorem withTable_slots : (D.withTable kt ot).slots = D.slots := rfl

end WithTable

namespace TablesAgree

variable {R : List ℕ} {D E : Data}

section Scan

variable {σ : Type} [DecidableEq σ]

end Scan

end TablesAgree

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.Certificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by decide +kernel

end Tile.Construction.Select.Select.BF



end

-- source: Tile.Construction.Select.BF1eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF1e data is the `BF` stock with the BF1e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF1e.keyTable BF1e.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF.data_last

end Tile.Construction.Select.Select.BF1e



end

-- source: Tile.Construction.Select.BF0oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF0o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by decide +kernel

end Tile.Construction.Select.Select.BF0o



end

-- source: Tile.Construction.Select.BF2eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF2e data is the `BF` stock with the BF2e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF2e.keyTable BF2e.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF.data_last

end Tile.Construction.Select.Select.BF2e



end

-- source: Tile.Construction.Select.BF3eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF3e data is the `BF` stock with the BF3e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF3e.keyTable BF3e.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF.data_last

end Tile.Construction.Select.Select.BF3e



end

-- source: Tile.Construction.Select.BF1oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF1o data is the `BF0o` stock with the BF1o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF1o.keyTable BF1o.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF0o.data_last

end Tile.Construction.Select.Select.BF1o



end

-- source: Tile.Construction.Select.BF2oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF2o data is the `BF0o` stock with the BF2o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF2o.keyTable BF2o.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF0o.data_last

end Tile.Construction.Select.Select.BF2o



end

-- source: Tile.Construction.Select.BF3oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF3o data is the `BF0o` stock with the BF3o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF3o.keyTable BF3o.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF0o.data_last

end Tile.Construction.Select.Select.BF3o



end

-- source: Tile.Construction.Passes.Lift.CopyFamily
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.CopyFamily

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Shear

@[simp] theorem identity_written (b : Bool) :
    written identityState b = b := by cases b <;> decide

end Tile.Construction.Passes.Lift.CopyFamily



end

-- source: Tile.Construction.Passes.Out.BtermLiftJCell
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute (xp xm yp ym zp zm)

/-- Neighbours are unit steps. -/
theorem nbr_P (c : Pt) (d : Direction 3) : nbr (P c) d = P (mv c d) := by
  obtain ⟨a, s⟩ := d
  funext i
  simp only [nbr, Position.translate, Direction.step, P, mv, dv]
  fin_cases a <;> cases s <;> fin_cases i <;>
    simp [AxisSign.coefficient, add_comm]

theorem mem_dirs (d : Direction 3) : d ∈ dirs := by
  obtain ⟨a, s⟩ := d
  fin_cases a <;> cases s <;> simp [dirs, xp, xm, yp, ym, zp, zm]

end Tile.Construction.Passes.Out.BtermLiftJ



end

-- source: Tile.Construction.Passes.Lift.Lift1JBase
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

section Mirror

open Tile.Construction.Passes.Lift.Lft1Reader (Role readerPos)

theorem readerTile_eq (p : Parity) (s : State) (b : Bool) (r : Role) :
    Tile.Construction.Passes.Lift.Lft1Reader.readerTile p s b r =
      relabel (spellC p s b) (readerTileL b r) := by
  funext e
  cases r <;> cases b <;>
    simp only [Tile.Construction.Passes.Lift.Lft1Reader.readerTile, readerTileL, relabel] <;>
    split_ifs <;> rfl

theorem readerPiece_eq (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Passes.Lift.Lft1Reader.readerPiece p s b =
      (readerPieceL b).map (relabelMove (spellC p s b)) := by
  simp only [Tile.Construction.Passes.Lift.Lft1Reader.readerPiece, readerPieceL, List.map_map]
  simp only [List.map_cons, List.map_nil, Function.comp_apply, relabelMove, readerTile_eq]

end Mirror

section Store

open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount)

theorem relabel_tile2 (g : LL → String) (d₁ : Direction 3) (g₁ : LL) (d₂ : Direction 3)
    (g₂ : LL) :
    relabel g (tile2L d₁ g₁ d₂ g₂) = Tile.Construction.Passes.Lift.Lft1Store.tile2 d₁ (g g₁) d₂
        (g g₂) := by
  funext e
  simp only [relabel, tile2L, Tile.Construction.Passes.Lift.Lft1Store.tile2]
  split_ifs <;> rfl

theorem rawStorePiece_eq (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Passes.Lift.Lft1Store.rawStorePiece p s b =
      (rawStorePieceL p b (written s b)).map (relabelMove (spellC p s b)) := by
  cases p <;>
  simp [Tile.Construction.Passes.Lift.Lft1Store.rawStorePiece, rawStorePieceL, relabelMove,
    Tile.Construction.Passes.Lift.Lft1Store.startTile, startTileL,
    Tile.Construction.Passes.Lift.Lft1Store.startSecondTile, startSecondTileL,
    Tile.Construction.Passes.Lift.Lft1Store.bridgeStartTile, bridgeStartTileL,
    Tile.Construction.Passes.Lift.Lft1Store.northCornerTile, northCornerTileL,
    Tile.Construction.Passes.Lift.Lft1Store.northRunTile, northRunTileL,
    Tile.Construction.Passes.Lift.Lft1Store.evenTerminal, evenTerminalL,
    Tile.Construction.Passes.Lift.Lft1Store.oddTerminal, oddTerminalL,
    relabel_tile2, spellC, spellW, baseL, Function.comp_def]

end Store

section Station

open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount)

open Tile.Construction.Passes.Lift.Lft1Return (returnPoints returnPoint predecessor successor)

open Tile.Construction.Passes.Lift.Lft1Station (northShift crossesDown crossesIn)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint nextPoint)

theorem changedStoreTile_eq (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 LL) :
    relabel (spellC p s b) (changedStoreTileL p (written s b) q t) =
      Tile.Construction.Passes.Lift.Lft1Station.changedStoreTile p s b q
          (relabel (spellC p s b) t) := by
  funext e
  simp only [relabel, changedStoreTileL, Tile.Construction.Passes.Lift.Lft1Station.changedStoreTile]
  split_ifs <;> rfl

theorem storeBridge_eq (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Passes.Lift.Lft1Station.storeBridge p s b =
      relabelMove (spellC p s b) (storeBridgeL p (written s b)) := by
  simp only [Tile.Construction.Passes.Lift.Lft1Station.storeBridge, storeBridgeL, relabelMove,
    relabel_tile2]
  rfl

theorem nativeStorePiece_eq (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Passes.Lift.Lft1Station.nativeStorePiece p s b =
      (nativeStorePieceL p b (written s b)).map (relabelMove (spellC p s b)) := by
  rw [Tile.Construction.Passes.Lift.Lft1Station.nativeStorePiece, rawStorePiece_eq,
      nativeStorePieceL,
    List.flatMap_map, List.map_flatMap]
  congr 1
  funext m
  obtain ⟨q, t⟩ := m
  simp only [Function.comp_apply, relabelMove]
  split_ifs with h <;>
    simp [relabelMove, changedStoreTile_eq, storeBridge_eq] <;> assumption

theorem nativeReturnPath_eq (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Passes.Lift.Lft1Station.nativeReturnPath p s b =
      (nativeReturnPathL p (written s b)).map (relabelMove (spellC p s b)) := by
  rw [Tile.Construction.Passes.Lift.Lft1Station.nativeReturnPath, nativeReturnPathL,
      List.map_flatMap]
  congr 1
  funext i
  have ht : relabel (spellC p s b) (changedReturnTileL p (written s b) i) =
      Tile.Construction.Passes.Lift.Lft1Station.changedReturnTile p s b i := by
    funext e
    simp only [relabel, changedReturnTileL, returnTileL,
      Tile.Construction.Passes.Lift.Lft1Station.changedReturnTile,
      Tile.Construction.Passes.Lift.Lft1Return.returnTile]
    split_ifs <;> rfl
  split_ifs with h
  · simp only [List.map_cons, List.map_nil, relabelMove, ht, returnBridgeL,
      Tile.Construction.Passes.Lift.Lft1Station.returnBridge, relabel_tile2]
    rfl
  · simp only [List.map_cons, List.map_nil, relabelMove, ht]

theorem changedLoTile_eq (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 LL) :
    relabel (spellC p s b) (changedLoTileL q t) =
      Tile.Construction.Passes.Lift.Lft1Station.changedLoTile p s b q
          (relabel (spellC p s b) t) := by
  funext e
  simp only [relabel, changedLoTileL, Tile.Construction.Passes.Lift.Lft1Station.changedLoTile]
  split_ifs <;> rfl

theorem loTail_eq (p : Parity) (s : State) (b : Bool) :
    (if p = .odd then Tile.Construction.Passes.Lift.Lft1Return.oddLoTail p s b
      else Tile.Construction.Passes.Lift.Lft1Return.evenLoTail p s b) =
      (if p = .odd then oddLoTailL else evenLoTailL).map (relabelMove (spellC p s b)) := by
  cases p <;>
    simp only [Tile.Construction.Passes.Lift.Lft1Return.oddLoTail, oddLoTailL,
      Tile.Construction.Passes.Lift.Lft1Return.evenLoTail, evenLoTailL, List.map_cons, List.map_nil,
      relabelMove, relabel_tile2, reduceCtorEq, if_true, if_false] <;> rfl

theorem nativeReturnPiece_eq (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Passes.Lift.Lft1Station.nativeReturnPiece p s b =
      (nativeReturnPieceL p (written s b)).map (relabelMove (spellC p s b)) := by
  rw [Tile.Construction.Passes.Lift.Lft1Station.nativeReturnPiece, nativeReturnPieceL,
      List.map_append,
    nativeReturnPath_eq, loTail_eq, loPieceL, List.map_map, List.map_map]
  congr 1
  congr 1
  funext m
  simp only [Function.comp_apply, relabelMove, changedLoTile_eq]

/-- **Mirror of the unsheared station**: the source station
`Tile.Construction.Passes.Lift.Lft1Station.stationPiece p s b` is the local station of shape
`(p, b, written s b)` spelled in the context `(p, s, b)`. -/
theorem stationPiece_eq (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Passes.Lift.Lft1Station.stationPiece p s b =
      (stationPieceL p b (written s b)).map (relabelMove (spellC p s b)) := by
  rw [Tile.Construction.Passes.Lift.Lft1Station.stationPiece, stationPieceL,
    Tile.Construction.Passes.Lift.Lft1Station.nativeStationPiece, nativeStationPieceL]
  simp only [List.map_append, readerPiece_eq, nativeStorePiece_eq, nativeReturnPiece_eq]
  congr 1
  · congr 1
    simp only [Tile.Construction.Passes.Lift.Lft1Guide.guidePiece, guidePieceL, List.map_map]
    congr 1
    funext i
    simp only [Function.comp_apply, relabelMove, Prod.mk.injEq, true_and]
    funext e
    simp only [relabel, guideTileL, Tile.Construction.Passes.Lift.Lft1Guide.guideTile]
    split_ifs <;> rfl
  · simp only [List.map_cons, List.map_nil, relabelMove, List.cons.injEq, Prod.mk.injEq,
      true_and, and_true]
    funext e
    simp only [relabel, forkTileL, Tile.Construction.Passes.Lift.Lft1Station.forkTile]
    split_ifs <;> rfl

end Station

section Shear

variable (base : LL → String)

theorem crossedGlue_relabel (a : MoveL) (up : Bool) :
    Tile.Construction.Passes.Lift.Lft1Shear.crossedGlue (relabelMove (spellW base) a) up =
      spellW base (crossedGlueL a up) := by
  simp only [Tile.Construction.Passes.Lift.Lft1Shear.crossedGlue, crossedGlueL, relabelMove,
      relabel]
  cases a.2 (if up then yp else ym) <;> rfl

theorem beforeBridge_relabel (a : MoveL) (c : LL) (up : Bool) :
    Tile.Construction.Passes.Lift.Lft1Shear.beforeBridge (relabelMove (spellW base) a)
        (spellW base c) up = relabelMove (spellW base) (beforeBridgeL a c up) := by
  simp only [Tile.Construction.Passes.Lift.Lft1Shear.beforeBridge, beforeBridgeL, relabelMove,
    Prod.mk.injEq, true_and]
  funext e
  simp only [Tile.Construction.Passes.Lift.Lft1Shear.setFace, setFaceL, relabel]
  split_ifs <;> rfl

theorem afterBridge_relabel (a : MoveL) (c : LL) (up : Bool) :
    Tile.Construction.Passes.Lift.Lft1Shear.afterBridge (relabelMove (spellW base) a)
        (spellW base c) up = relabelMove (spellW base) (afterBridgeL a c up) := by
  simp only [Tile.Construction.Passes.Lift.Lft1Shear.afterBridge, afterBridgeL, relabelMove,
    Prod.mk.injEq, true_and]
  funext e
  simp only [Tile.Construction.Passes.Lift.Lft1Shear.setFace, setFaceL, relabel]
  split_ifs <;> rfl

theorem bridgeMoves_relabel (a b : MoveL) (c : LL) (up : Bool) :
    Tile.Construction.Passes.Lift.Lft1Shear.bridgeMoves (relabelMove (spellW base) a)
        (relabelMove (spellW base) b) (spellW base c) up =
      (bridgeMovesL a b c up).map (relabelMove (spellW base)) := by
  simp only [Tile.Construction.Passes.Lift.Lft1Shear.bridgeMoves, bridgeMovesL, List.map_map]
  congr 1
  funext k
  simp only [Function.comp_apply, relabelMove, Prod.mk.injEq, true_and]
  funext e
  simp only [Tile.Construction.Passes.Lift.Lft1Shear.bridgeTile, bridgeTileL, relabel]
  split_ifs <;> rfl

theorem shearGo_relabel : ∀ (L : List MoveL) (o sp : MoveL),
    Tile.Construction.Passes.Lift.Lft1Shear.shearGo (relabelMove (spellW base) o)
        (relabelMove (spellW base) sp) (L.map (relabelMove (spellW base))) =
      (shearGoL o sp L).map (relabelMove (spellW base))
  | [], _, _ => rfl
  | cur :: rest, o, sp => by
    have hup : Tile.Construction.Passes.Lift.Lft1Shear.crossesUp (relabelMove (spellW base) o)
        (relabelMove (spellW base) cur) = crossesUpL o cur := rfl
    have hdn : Tile.Construction.Passes.Lift.Lft1Shear.crossesDown (relabelMove (spellW base) o)
        (relabelMove (spellW base) cur) = crossesDownL o cur := rfl
    have hsh : Tile.Construction.Passes.Lift.Lft1Shear.shifted (relabelMove (spellW base) cur) =
        relabelMove (spellW base) (shiftedL cur) := rfl
    simp only [List.map_cons, Tile.Construction.Passes.Lift.Lft1Shear.shearGo, shearGoL, hup, hdn,
        hsh,
      crossedGlue_relabel]
    split_ifs
    · rw [beforeBridge_relabel, bridgeMoves_relabel, afterBridge_relabel,
        shearGo_relabel rest cur]
      simp
    · rw [beforeBridge_relabel, bridgeMoves_relabel, afterBridge_relabel,
        shearGo_relabel rest cur]
      simp
    · rw [shearGo_relabel rest cur]
      simp

/-- **The shear commutes with spelling**: shearing the spelled moves is
spelling the sheared local moves (crossed glues and bridge labels included). -/
theorem shearMoves_relabel (L : List MoveL) :
    Tile.Construction.Passes.Lift.Lft1Shear.shearMoves (L.map (relabelMove (spellW base))) =
      (shearMovesL L).map (relabelMove (spellW base)) := by
  cases L with
  | nil => rfl
  | cons first rest =>
    simp only [List.map_cons, Tile.Construction.Passes.Lift.Lft1Shear.shearMoves, shearMovesL]
    exact shearGo_relabel base rest first (shiftedL first)

end Shear

/-- **Mirror of the sheared station**: `Tile.Construction.Passes.Lift.Lft1Shear.shearedStationPiece
p s b` is the sheared local station of shape `(p, b, written s b)`, spelled in
context `(p, s, b)`. -/
theorem shearedStationPiece_eq (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Passes.Lift.Lft1Shear.shearedStationPiece p s b =
      (stationL p b (written s b)).map (relabelMove (spellC p s b)) := by
  rw [Tile.Construction.Passes.Lift.Lft1Shear.shearedStationPiece, stationPiece_eq, stationL]
  exact shearMoves_relabel (baseL p s b) _

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P nbr_P)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint)

theorem allLab_sound {f : LL → Bool} {t : PhysicalTile 3 LL} (h : allLab f t = true)
    (e : Direction 3) (l : LL) (ht : t e = some l) : f l = true := by
  have := (List.all_eq_true.mp h) e (mem_dirs e)
  rw [ht] at this
  exact this

theorem tag'_cur (p : Parity) (s : State) (b b' : Bool) (q q' : State) (l : LL)
    (h : isCur l = true) : tag' p s b q l = tag' p s b' q' l := by
  cases l with
  | lo nxt n => cases nxt <;> simp_all [isCur, tag']
  | _ => simp_all [isCur, tag']

/-- Current-state labels are tagged independently of the bit and the successor. -/
theorem relabel_tag'_cur {t : PhysicalTile 3 LL} (h : allLab isCur t = true) (p : Parity)
    (s : State) (b b' : Bool) (q q' : State) :
    relabel (tag' p s b q) t = relabel (tag' p s b' q') t := by
  funext e
  simp only [relabel]
  cases ht : t e with
  | none => rfl
  | some l =>
    have hl := allLab_sound h e l ht
    simp only [Option.map_some]
    exact congrArg some (tag'_cur p s b b' q q' l hl)

theorem readerTile_cur : ∀ (b : Bool) (r : Tile.Construction.Passes.Lift.Lft1Reader.Role),
    allLab isCur (readerTileL b r) = true := by decide

attribute [local irreducible] stockG

theorem P_P3 (q : Position 3) : P (P3 q) = q := by
  funext i
  fin_cases i <;> rfl

end Tile.Construction.Passes.Lift.Lift1J



end

-- source: Tile.Construction.Passes.Lift.Lift1RouteJBase
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1RouteJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Lift.Lift1J (Parity Pt SMove relabel relabelMove)

section Mirror

open Tile.Construction.Passes.Lift.Lft1Route (point prior)

open Tile.Construction.Passes.Fan.StructuralGuide (toward)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints headPoints)

end Mirror

section Shear

variable (base : LR → String)

end Shear

section LocalCheck

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P nbr_P)

open Tile.Construction.Passes.Lift.Lift1J (P3 dirTo P_P3)

end LocalCheck

section RouteRef

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs)

open Tile.Construction.Passes.Lift.Lift1J (tileEqB)

theorem inFaceR (en : EntR) (h : (en.t en.ind).isSome = true) :
    en.t en.ind = some (inLabR en) := by
  unfold inLabR
  cases ht : en.t en.ind with
  | none => rw [ht] at h; exact absurd h (by simp)
  | some l => rfl

end RouteRef

end Tile.Construction.Passes.Lift.Lift1RouteJ



end

-- source: Tile.Construction.Passes.Lift.Lift1J
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P nbr_P)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint)

attribute [local irreducible] stockG

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

section Route

variable {L' : Type} [DecidableEq L']

/-- **A checked station is a good route** in any system `S` in which every
producing face of a station tile admits exactly the next tile, every blank
non-receiving face admits nothing, and the fork's exit face admits exactly the
exit tile `X`. -/
theorem good_of_ck (S : System 3 L') (p : Parity) (b final : Bool) (M : Ent → PhysicalTile 3 L')
    (X : PhysicalTile 3 L') (Lall : List Ent)
    (hout : ∀ en ∈ Lall, ∀ en' ∈ Lall, en'.ind.opposite ≠ en.ind →
      en.t en'.ind.opposite = some (inLab en') →
      incomingTiles S (M en) en'.ind.opposite = {M en'})
    (hblank : ∀ en ∈ Lall, ∀ e, e ≠ en.ind → en.t e = none → incomingTiles S (M en) e = ∅)
    (hexit : ∀ en ∈ Lall, exitDir final ≠ en.ind → en.t (exitDir final) = some (exitLab final) →
      incomingTiles S (M en) (exitDir final) = {X}) :
    ∀ (pred : Pt) (L : List Ent), (∀ x ∈ L, x ∈ Lall) → stationCk p b final pred L = true →
      GoodRoute S (guardSet b final) (P pred)
        (L.map (fun en => (P en.c, M en)) ++ [(P (exitCell final), X)])
  | _, [], _, _ => trivial
  | pred, [en], hsub, h => by
    have hen := hsub en (by simp)
    simp only [stationCk, stepOK, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
      List.all_eq_true] at h
    obtain ⟨⟨-, -⟩, ⟨⟨⟨hmv, hlab⟩, hne⟩, hall⟩⟩ := h
    refine ⟨⟨exitDir final, (by rw [nbr_P, hmv]), hexit en hen hne hlab, fun e he => ?_⟩, trivial⟩
    have := hall e (mem_dirs e)
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq,
      Option.isNone_iff_eq_none, List.contains_cons, List.contains_nil, Bool.or_false] at this
    rcases this with (((h1 | ⟨h2, h3⟩) | ⟨h4, h5⟩) | h6)
    · exact absurd h1 he
    · left; rw [nbr_P, h3]
    · right; right; exact hblank en hen e h4 h5
    · right; left
      rw [nbr_P]
      simp only [guardSet, Finset.mem_insert, Finset.mem_singleton]
      rcases h6 with h6 | h6
      · left; rw [h6]
      · right; rw [h6]
  | pred, en :: en' :: rest, hsub, h => by
    have hen := hsub en (by simp)
    have hen' := hsub en' (by simp)
    simp only [stationCk, stepOK, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
      List.all_eq_true] at h
    obtain ⟨⟨⟨-, -⟩, ⟨⟨⟨hmv, hlab⟩, hne⟩, hall⟩⟩, hrest⟩ := h
    refine ⟨⟨en'.ind.opposite, (by rw [nbr_P, hmv]),
      hout en hen en' hen' hne hlab, fun e he => ?_⟩, ?_⟩
    · have := hall e (mem_dirs e)
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq,
        Option.isNone_iff_eq_none, List.contains_cons, List.contains_nil, Bool.or_false] at this
      rcases this with (((h1 | ⟨h2, h3⟩) | ⟨h4, h5⟩) | h6)
      · exact absurd h1 he
      · left; rw [nbr_P, h3]
      · right; right; exact hblank en hen e h4 h5
      · right; left
        rw [nbr_P]
        simp only [guardSet, Finset.mem_insert, Finset.mem_singleton]
        rcases h6 with h6 | h6
        · left; rw [h6]
        · right; rw [h6]
    · have := good_of_ck S p b final M X Lall hout hblank hexit en.c (en' :: rest)
        (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hrest
      simpa using this

end Route

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

theorem P_add (a b : Pt) : Position.translate (P a) (P b) = P (a + b) := by
  funext i
  fin_cases i <;> simp [P, Position.translate]

theorem translate_P_shift (v : Position 3) (c : Pt) :
    Position.translate (P (-32, 0, 0)) (Position.translate v (P c)) =
      Position.translate v (P (c.1 - 32, c.2.1, c.2.2)) := by
  rw [Position.translate_commute, P_add]
  congr 2
  obtain ⟨x, y, z⟩ := c
  simp only [Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

end Driver

theorem annotate_map : ∀ (pr : Pt) (L : List MoveL),
    (annotate pr L).map (fun en => (P en.c, en.t)) = L
  | _, [] => rfl
  | pr, m :: rest => by simp [annotate, P_P3, annotate_map]

theorem ents_map (p : Parity) (b w : Bool) :
    (ents p b w).map (fun en => (P en.c, en.t)) = stationL p b w := annotate_map _ _

theorem spellG_tag (p : Parity) (s : State) (b : Bool) (l : LL) :
    spellG (tag p s b l) = spellC p s b l := by
  cases l with
  | lo nxt n => cases nxt <;> rfl
  | _ => rfl

theorem relabel_relabel {α β γ : Type} (g : β → γ) (h : α → β) (t : PhysicalTile 3 α) :
    relabel g (relabel h t) = relabel (g ∘ h) t := by
  funext e
  simp [relabel, Option.map_map]

theorem spellG_comp_tag (p : Parity) (s : State) (b : Bool) :
    spellG ∘ tag p s b = spellC p s b := funext (spellG_tag p s b)

/-- **The driver's stations are the source stations**: with the source
spelling, the template of `(s, b)` is `Tile.Construction.Passes.Lift.Lft1Shear.shearedStationPiece p
s b` translated by `v`. -/
theorem template_source (p : Parity) (v : Position 3) (s : State) (b : Bool) :
    (liftDriver (relabel spellG) p v).template s b =
      (Tile.Construction.Passes.Lift.Lft1Shear.shearedStationPiece p s b).map
          (translateMove v) := by
  rw [shearedStationPiece_eq, ← ents_map]
  simp only [liftDriver, List.map_map]
  congr 1
  funext en
  simp [relabelMove, relabel_relabel, spellG_comp_tag]

/-- The first move of a station is the source reader LU. -/
theorem first_source (p : Parity) (v : Position 3) (s : State) (b : Bool) :
    (liftDriver (relabel spellG) p v).first s b =
      translateMove v (pos (-1) 1 1, Tile.Construction.Passes.Lift.Lft1Reader.readerTile p s
          b .lu) := by
  simp only [liftDriver, relabel_relabel, spellG_comp_tag, readerTile_eq]
  rfl

/-- **The final exit is the keyed route's reset input**: at a productive final
state, the label the last fork produces on `yp` is the source reset-start
label `Tile.Construction.Passes.Lift.Lft1Route.resetStart p k` received by the route's first
tile. -/
theorem final_reset_spell (p : Parity) (q : State)
    (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (hk : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey q = some k) :
    spellG (.rdr p q .reset) = Tile.Construction.Passes.Lift.Lft1Route.resetStart p k := by
  unfold Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey at hk
  cases hf : finalKey q with
  | none => rw [hf] at hk; cases hk
  | some f =>
    rw [hf] at hk
    cases f <;> cases hk <;>
      (change resetStartSpell p q = _
       delta resetStartSpell Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell
       rw [hf]
       rfl)

section SourcePass

open Tile.Construction.Passes.Lift.Lft1Shear (shearGo shearMoves shifted crossesUp crossesDown crossedGlue beforeBridge afterBridge bridgeMoves stationAt stationRun shearedPass orderedPass)

theorem shearGo_append (b : SMove) (B : List SMove) (hb : b.1 1 < 13) :
    ∀ (A : List SMove) (o sp : SMove), (lastOf o A).1 1 < 13 →
      shearGo o sp (A ++ b :: B) = shearGo o sp A ++ shearGo b (shifted b) B
  | [], o, sp, ho => by
    have hu : crossesUp o b = false := by
      simp only [crossesUp, decide_eq_false_iff_not, not_and, not_le]; intro; exact hb
    have hd : crossesDown o b = false := by
      simp only [crossesDown, decide_eq_false_iff_not, not_and, not_lt]
      intro h; simp only [lastOf] at ho; omega
    simp [shearGo, hu, hd]
  | a :: A, o, sp, ho => by
    have ih := shearGo_append b B hb A a
    simp only [List.cons_append, shearGo]
    split_ifs <;> simp [ih _ ho]

theorem shearMoves_append (A B : List SMove) (a : SMove) (b : SMove)
    (ha : (lastOf a A).1 1 < 13) (hb : b.1 1 < 13) :
    shearMoves ((a :: A) ++ (b :: B)) = shearMoves (a :: A) ++ shearMoves (b :: B) := by
  simp only [List.cons_append, shearMoves]
  exact shearGo_append b B hb A a (shifted a) ha

@[simp] theorem pos_apply0 (x y z : ℤ) : pos x y z 0 = x := rfl

@[simp] theorem pos_apply1 (x y z : ℤ) : pos x y z 1 = y := rfl

@[simp] theorem pos_apply2 (x y z : ℤ) : pos x y z 2 = z := rfl

theorem shearGo_tx (d : ℤ) : ∀ (A : List SMove) (o sp : SMove),
    shearGo (tx d o) (tx d sp) (A.map (tx d)) = (shearGo o sp A).map (tx d)
  | [], _, _ => rfl
  | a :: A, o, sp => by
    have hu : crossesUp (tx d o) (tx d a) = crossesUp o a := by rfl
    have hd : crossesDown (tx d o) (tx d a) = crossesDown o a := by rfl
    have hs : shifted (tx d a) = tx d (shifted a) := rfl
    have hg : ∀ up, crossedGlue (tx d o) up = crossedGlue o up := fun _ => rfl
    have hbb : ∀ m g up, beforeBridge (tx d m) g up = tx d (beforeBridge m g up) :=
      fun _ _ _ => rfl
    have hab : ∀ m g up, afterBridge (tx d m) g up = tx d (afterBridge m g up) :=
      fun _ _ _ => rfl
    have hbm : ∀ m m' g up, bridgeMoves (tx d m) (tx d m') g up =
        (bridgeMoves m m' g up).map (tx d) := by
      intro m m' g up
      simp [bridgeMoves, tx, List.map_map, Function.comp_def]
    simp only [List.map_cons, shearGo, hu, hd, hs, hg]
    split_ifs <;> simp [hbb, hab, hbm, shearGo_tx d A]

theorem shearMoves_tx (d : ℤ) (A : List SMove) :
    shearMoves (A.map (tx d)) = (shearMoves A).map (tx d) := by
  cases A with
  | nil => rfl
  | cons a A =>
    simp only [List.map_cons, shearMoves]
    have hs : shifted (tx d a) = tx d (shifted a) := rfl
    rw [hs, shearGo_tx]

theorem lastOf_append (o z : SMove) : ∀ (X : List SMove), lastOf o (X ++ [z]) = z
  | [] => rfl
  | a :: X => lastOf_append a z X

theorem lastOf_map_tx (d : ℤ) : ∀ (o : SMove) (X : List SMove),
    lastOf (tx d o) (X.map (tx d)) = tx d (lastOf o X)
  | _, [] => rfl
  | _, a :: X => lastOf_map_tx d a X

/-- A source station starts at the LU `(-1,1,1)` and ends at the fork `(31,1,0)`. -/
theorem stationPiece_ends (p : Parity) (s : State) (b : Bool) :
    ∃ a A, Tile.Construction.Passes.Lift.Lft1Station.stationPiece p s b = a :: A ∧ a.1 1 = 1 ∧
      (lastOf a A).1 1 = 1 := by
  rw [stationPiece_eq]
  refine ⟨relabelMove (spellC p s b) (pos (-1) 1 1, readerTileL b .lu),
    ((((readerPieceL b).tail ++ nativeStorePieceL p b (written s b) ++
      nativeReturnPieceL p (written s b)) ++ guidePieceL)).map (relabelMove (spellC p s b)) ++
      [relabelMove (spellC p s b) (pos 31 1 0, forkTileL)], ?_, rfl, ?_⟩
  · simp [stationPieceL, nativeStationPieceL, readerPieceL,
      Tile.Construction.Passes.Lift.Lft1Reader.readerPos, List.map_append]
  · rw [lastOf_append]
    rfl

theorem stationAt_ends (p : Parity) (s : State) (b : Bool) (i : ℕ) :
    ∃ a A, stationAt p s b i = a :: A ∧ a.1 1 = 1 ∧ (lastOf a A).1 1 = 1 := by
  obtain ⟨a, A, h, ha, hl⟩ := stationPiece_ends p s b
  refine ⟨tx (32 * (i : ℤ)) a, A.map (tx (32 * (i : ℤ))), ?_, ?_, ?_⟩
  · simp only [stationAt, h, List.map_cons]
    rfl
  · simpa [tx] using ha
  · rw [lastOf_map_tx]
    simpa [tx] using hl

theorem shearMoves_stationAt (p : Parity) (s : State) (b : Bool) (i : ℕ) :
    shearMoves (stationAt p s b i) =
      (Tile.Construction.Passes.Lift.Lft1Shear.shearedStationPiece p s b).map
          (tx (32 * (i : ℤ))) := by
  have : stationAt p s b i =
      (Tile.Construction.Passes.Lift.Lft1Station.stationPiece p s b).map (tx (32 * (i : ℤ))) := rfl
  rw [this, shearMoves_tx]
  rfl

/-- The source keyed route starts at the reset tail's first cell, `y = 2`. -/
theorem routePieceN_head (p : Parity) (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (n : ℕ) :
    ∃ r R, Tile.Construction.Passes.Lift.Lft1Route.routePieceN p k n = r :: R ∧ r.1 1 = 2 := by
  simp only [Tile.Construction.Passes.Lift.Lft1Route.routePieceN,
    Tile.Construction.Passes.Lift.Lft1Route.tailPiece,
        Tile.Construction.Passes.Lift.Lft1Route.serialPiece,
    Tile.Construction.Passes.Delay.StructuralRouteGeometry.tailPoints,
    Tile.Construction.Passes.Fan.StructuralGuide.polyline]
  simp only [List.length_cons, List.finRange_succ, List.map_cons,
    List.cons_append]
  exact ⟨_, _, rfl, by simp [Tile.Construction.Passes.Lift.Lft1Route.point]⟩

theorem translate_tx (p : Parity) (v : Position 3) (k : ℕ) (d : ℤ) (m : SMove)
    (hv : v = P (d + 32 * (k : ℤ), 0, 0)) :
    translateMove ((liftDriver (relabel spellG) p v).origin k) (translateMove v m) =
      tx d m := by
  have ho : ∀ a, (liftDriver (relabel spellG) p v).origin k a = (k : ℤ) * P (-32, 0, 0) a :=
    fun a => Tile.Construction.Passes.Driver.Driver.origin_apply _ k a
  simp only [translateMove, tx, Prod.mk.injEq, and_true]
  funext a
  rw [Position.translate_apply, Position.translate_apply, ho, hv]
  fin_cases a <;> simp [P] <;> ring

/-- **The station part of the source pass is the driver's row.**  For a word
`bits` read from state `s`, with station `j` at `x + 32 (i + j)`, the shear of
the station sequence is the driver's station moves at offset
`32 (i + |bits| - 1)`. -/
theorem shear_stationRun (p : Parity) :
    ∀ (bits : List Bool) (s : State) (i : ℕ) (v : Position 3), bits ≠ [] →
      v = P (32 * ((i : ℤ) + bits.length - 1), 0, 0) →
      shearMoves (stationRun p s i bits).1 = passMoves (liftDriver (relabel spellG) p v) s bits
  | [], _, _, _, h, _ => absurd rfl h
  | [b], s, i, v, _, hv => by
    simp only [stationRun, List.append_nil, passMoves, List.length_nil]
    rw [shearMoves_stationAt]
    simp only [Tile.Construction.Passes.Driver.Driver.placed, template_source, List.map_map]
    congr 1
    funext m
    refine (translate_tx p v 0 (32 * (i : ℤ)) m ?_).symm
    rw [hv]
    congr 2
    simp
  | b :: b' :: w, s, i, v, _, hv => by
    obtain ⟨a, A, ha, -, hl⟩ := stationAt_ends p s b i
    obtain ⟨r, R, hr, hr1, -⟩ := stationAt_ends p (step s b) b' (i + 1)
    have hrest : (stationRun p (step s b) (i + 1) (b' :: w)).1 =
        r :: (R ++ (stationRun p (step (step s b) b') (i + 1 + 1) w).1) := by
      simp only [stationRun, hr, List.cons_append]
    rw [show (stationRun p s i (b :: b' :: w)).1 =
      stationAt p s b i ++ (stationRun p (step s b) (i + 1) (b' :: w)).1 by
        simp only [stationRun], ha, hrest,
      shearMoves_append A _ a r (by rw [hl]; norm_num) (by rw [hr1]; norm_num), ← ha, ← hrest,
      shear_stationRun p (b' :: w) (step s b) (i + 1) v (by simp)
        (by rw [hv]; congr 2; simp; ring)]
    change _ = (liftDriver (relabel spellG) p v).placed s b (b' :: w).length ++ _
    congr 1
    rw [shearMoves_stationAt]
    simp only [Tile.Construction.Passes.Driver.Driver.placed, template_source, List.map_map]
    congr 1
    funext m
    refine (translate_tx p v (b' :: w).length (32 * (i : ℤ)) m ?_).symm
    rw [hv]
    congr 2
    simp
    ring

theorem lastOf_append_cons (o c : SMove) : ∀ (A C : List SMove),
    lastOf o (A ++ c :: C) = lastOf c C
  | [], _ => rfl
  | a :: A, C => lastOf_append_cons a c A C

theorem stationRun_ends (p : Parity) : ∀ (bits : List Bool) (s : State) (i : ℕ), bits ≠ [] →
    ∃ a A, (stationRun p s i bits).1 = a :: A ∧ (lastOf a A).1 1 = 1
  | [], _, _, h => absurd rfl h
  | [b], s, i, _ => by
    obtain ⟨a, A, ha, -, hl⟩ := stationAt_ends p s b i
    exact ⟨a, A, by simp [stationRun, ha], hl⟩
  | b :: b' :: w, s, i, _ => by
    obtain ⟨a, A, ha, -, -⟩ := stationAt_ends p s b i
    obtain ⟨r, R, hr, hl⟩ := stationRun_ends p (b' :: w) (step s b) (i + 1) (by simp)
    refine ⟨a, A ++ r :: R, ?_, by rw [lastOf_append_cons]; exact hl⟩
    rw [show (stationRun p s i (b :: b' :: w)).1 =
      stationAt p s b i ++ (stationRun p (step s b) (i + 1) (b' :: w)).1 by
        simp only [stationRun], ha, hr]
    rfl

/-- **The source LIFT_1 pass is the driver's row followed by the keyed route**:
`Tile.Construction.Passes.Lift.Lft1Shear.shearedPass p k bits` (read from `initial`, stations at
`x = 32 j`, one shear of the whole sequence) is the driver's station moves at
offset `32 (|bits| - 1)` followed by the sheared keyed route. -/
theorem shearedPass_source (p : Parity) (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (bits : List Bool) (hb : bits ≠ []) :
    shearedPass p k bits =
      passMoves (liftDriver (relabel spellG) p (P (32 * ((bits.length : ℤ) - 1), 0, 0)))
          initial bits ++
        shearMoves (Tile.Construction.Passes.Lift.Lft1Route.routePieceN p k bits.length) := by
  obtain ⟨b, w, rfl⟩ := List.exists_cons_of_ne_nil hb
  obtain ⟨r, R, hr, hr1⟩ := routePieceN_head p k (b :: w).length
  obtain ⟨a', A', hA', hl⟩ := stationRun_ends p (b :: w) initial 0 hb
  rw [shearedPass, orderedPass, hA', hr,
    shearMoves_append A' R a' r (by rw [hl]; norm_num) (by rw [hr1]; norm_num),
    ← hA', ← hr, shear_stationRun p (b :: w) initial 0
      (P (32 * (((b :: w).length : ℤ) - 1), 0, 0)) hb (by simp)]

end SourcePass

theorem comp_spellW_of_noShear (h : String → String) (g : LL → String) (l : LL)
    (hl : noShearL l = true) : h (spellW g l) = spellW (h ∘ g) l := by
  cases l <;> first | rfl | simp [noShearL] at hl

theorem noShear_all : ∀ (p : Parity) (b w : Bool), noShearOK p b w = true := by decide

/-- **The copy stations are the local stations, copy-spelled.** -/
theorem copyStation_eq (p : Parity) (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode) (b : Bool) :
    Tile.Construction.Passes.Lift.CopyFamily.shearedStationPiece p j mu b =
      (stationL p b b).map (relabelMove (spellW (Tile.Construction.Passes.Lift.CopyFamily.copySpell
          j mu ∘
        baseL p Tile.Construction.Passes.Lift.CopyFamily.identityState b))) := by
  rw [stationL, ← shearMoves_relabel]
  unfold Tile.Construction.Passes.Lift.CopyFamily.shearedStationPiece
    Tile.Construction.Passes.Lift.CopyFamily.copyStationPiece
  rw [stationPiece_eq, Tile.Construction.Passes.Lift.CopyFamily.identity_written, List.map_map]
  congr 1
  apply List.map_congr_left
  intro m hm
  have hns := (List.all_eq_true.mp (noShear_all p b b)) m hm
  simp only [Function.comp_apply, relabelMove, Prod.mk.injEq, true_and]
  funext e
  simp only [Tile.Construction.Passes.Lift.CopyFamily.copyTile, relabel, Option.map_map]
  cases ht : m.2 e with
  | none => rfl
  | some l =>
    simp only [Option.map_some, Function.comp_apply]
    exact congrArg some (comp_spellW_of_noShear _ _ l (allLab_sound hns e l ht))

theorem spellG2_tag (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode) (p : Parity) (s : State) (b : Bool)
        (l : LL) :
    spellG2 j mu (tag p s b l) =
      spellW (Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu ∘ baseL p s b) l := by
  cases l with
  | lo nxt n => cases nxt <;> rfl
  | _ => rfl

/-- **LIFT_2/LIFT_3 stations are LIFT_1 driver templates**: at the identity
state, with the copy spelling, the driver's template is the copy pass's
sheared station, translated. -/
theorem template_copy (p : Parity) (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode) (v : Position 3) (b : Bool) :
    (liftDriver (relabel (spellG2 j mu)) p v).template
        Tile.Construction.Passes.Lift.CopyFamily.identityState b =
      (Tile.Construction.Passes.Lift.CopyFamily.shearedStationPiece p j mu b).map
          (translateMove v) := by
  rw [copyStation_eq, ← ents_map]
  simp only [liftDriver, Tile.Construction.Passes.Lift.CopyFamily.identity_written, List.map_map]
  congr 1
  funext en
  simp only [Function.comp_apply, relabelMove, relabel_relabel]
  congr 3
  funext l
  exact spellG2_tag j mu p _ b l

section Seam

open Tile.Construction.Labels.StringReplaceCertificate

end Seam

end Tile.Construction.Passes.Lift.Lift1J



end

-- source: Tile.Construction.Passes.Lift.Lift1RouteJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1RouteJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Lift.Lift1J (Parity Pt SMove relabel relabelMove tx lastOf)

section Translate

open Tile.Construction.Passes.Fan.StructuralGuide (toward axisSegment polyline)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints lowerCorners)

open Tile.Construction.Passes.Lift.Lift1J (pos_apply0 pos_apply1 pos_apply2)

end Translate

section Blocks

open Tile.Construction.Passes.Lift.Lft1Shear (shearGo shearMoves shifted crossesUp crossesDown)

open Tile.Construction.Passes.Lift.Lift1J (shearMoves_append shearMoves_tx lastOf_append_cons lastOf_map_tx pos_apply0 pos_apply1 pos_apply2)

variable (p : Parity) (k : RouteKey)

end Blocks

section LocalRoute

open Tile.Construction.Passes.Lift.Lft1Shear (shearMoves)

open Tile.Construction.Passes.Lift.Lift1J (shearMoves_tx)

end LocalRoute

section BlockGood

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv P nbr_P blk GoodRoute GoodStep)

variable {L' : Type} [DecidableEq L']

end BlockGood

section Assemble

attribute [local irreducible] eT eLo eW eH luE TR LoR WR HR

open Tile.Construction.Passes.Out.BtermLiftJ (P blk GoodRoute)

variable {L' : Type} [DecidableEq L']

section Generic

variable (S : System 3 L') (M : PhysicalTile 3 LR → PhysicalTile 3 L')
  (lo : Bool → List EntR) (w h : List EntR) (lu : EntR) (n : ℕ)
  (hLo : ∀ f s, GoodRoute S (BR n) (P ((31, 8, 5) + s))
    ((lo f).map (mvS M s) ++ [mvS M s (headE w)]))
  (hWc : ∀ m : ℕ, 1 ≤ m → m < n → GoodRoute S (BR n) (P ((30, 8, 5) + sh32 (m : ℤ)))
    (w.map (mvS M (sh32 (m : ℤ))) ++ [mvS M (sh32 ((m : ℤ) - 1)) (headE (lo false))]))
  (hWl : GoodRoute S (BR n) (P ((30, 8, 5) + sh32 0))
      (w.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) (headE h)]))
  (hH : GoodRoute S (BR n) (P ((-1, 8, 5) + sh32 0))
      (h.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) lu]))
  (eLo : ∀ f, (lo f).getLast?.map EntR.c = some (30, 8, 5))
  (eWl : w.getLast?.map EntR.c = some (-1, 8, 5))
  (nW : w ≠ []) (nH : h ≠ []) (nLo : ∀ f, lo f ≠ [])

include hLo hWc hWl hH eLo eWl nW nH nLo

end Generic

end Assemble

section Geometry

open Tile.Construction.Passes.Out.BtermLiftJ (P)

attribute [local irreducible] cT cS cH

end Geometry

section RouteJ

open Tile.Construction.Passes.Out.BtermLiftJ (P)

variable {L' : Type} [DecidableEq L']

end RouteJ

section Source

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Lift.Lift1J (P3 P_P3 relabel_relabel)

theorem annotateR_mvS {L' : Type} (M : PhysicalTile 3 LR → PhysicalTile 3 L') (i : ℤ) :
    ∀ (pr : Pt) (L : List MoveR), (annotateR pr L).map (mvS M (sh32 i)) =
      (L.map (txR (32 * i))).map fun m => (m.1, M m.2)
  | _, [] => rfl
  | pr, m :: L => by
    simp only [annotateR, List.map_cons, annotateR_mvS M i _ L, List.cons.injEq, and_true]
    simp only [mvS, txR, Prod.mk.injEq, and_true]
    funext a
    fin_cases a <;> simp [P, P3, sh32, pos]

theorem mem_eT_head : (headE eT).c = (31, 2, 0) := by decide

/-- **The route moves with the source spelling are the sheared source route**,
then LIFT_2's LU stand-in (spelled: the launch on `zm`). -/
theorem routeM_source (p : Parity) (k : RouteKey) (n : ℕ) (hn : 1 ≤ n) :
    routeM (fun t => relabel spellGR (relabel (tagR p k) t)) n =
      Tile.Construction.Passes.Lift.Lft1Shear.shearMoves
          (Tile.Construction.Passes.Lift.Lft1Route.routePieceN p k n) ++
        [(P (-1, 18, 8), relabel (spellR p k) luTileR)] := by
  have hrel : (fun t => relabel spellGR (relabel (tagR p k) t)) = relabel (spellR p k) := by
    funext t; rw [relabel_relabel]; rfl
  rw [hrel, shearedRoute_eq p k n hn]
  simp only [routeM, headM, segG, routeR, List.map_append, List.map_flatMap, eT, eLo, eW, eH,
    annotateR_mvS, List.map_map]
  simp only [List.append_assoc]
  -- The head block and the LU stand-in are matched explicitly; left to `congr`, their equality
  -- is found by unfolding the concrete head route.
  have h0 : (fun m : MoveR => (m.1, relabel (spellR p k) m.2)) ∘ txR (32 * 0) =
      relabelMove (spellR p k) := by
    funext m
    obtain ⟨q, t⟩ := m
    simp only [Function.comp_apply, txR, relabelMove, mul_zero, add_zero, Prod.mk.injEq, and_true]
    funext a
    fin_cases a <;> rfl
  have h3 : List.map (mvS (relabel (spellR p k)) (sh32 0)) [luE] =
      [(P (-1, 18, 8), relabel (spellR p k) luTileR)] := by
    simp [mvS, sh32, luE]
  rw [h0, h3]
  congr 1
  · congr 1; funext m; simp [relabelMove, txR]; ring_nf

end Source

section Run

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Lift.Lift1J (ents Ent liftDriver t0Tile exitTile exitCell allShapes GLab tag P_add)

open Tile.Construction.Passes.Driver (Driver)

open Tile.Geometry.Segments (pieceBoxes Covers ClipApart InBox)

open Tile.Geometry.Shear (shear shearBoxes)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerCorners lowerPoints headCorners headPoints)

open Tile.Construction.Passes.Lift.Lift1J (P3)

variable {L' : Type} [DecidableEq L']

theorem eT_ne : eT ≠ [] := by
  have h : eT.isEmpty = false := by decide
  simpa using h

end Run

end Tile.Construction.Passes.Lift.Lift1RouteJ



end

-- source: Tile.Construction.Intake.DeliveryLinkTypes
section

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryLinks

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame)

theorem place_step (f : NativeFrame) (p : Position 3) (e : Direction 3) :
    f.place (Position.translate e.step p) =
      Position.translate (Tile.Construction.Family.OwnedFrame.turnJ f.turn e).step (f.place p) := by
  unfold NativeFrame.place
  rw [QuarterTurn.rotate_step]
  show f.origin + ((QuarterTurn.rotateDirection _ e).step + _) =
    (QuarterTurn.rotateDirection _ e).step + (f.origin + _)
  exact add_left_comm _ _ _

end Tile.Construction.Intake.DeliveryLinks



end

-- source: Tile.Construction.Passes.Lift.PaintChain
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PaintChain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

/-- The last move of a chain `X ++ [m]` bonds to `m`. -/
theorem BondChain.last_bonds (m : SMove) : ∀ (xs : List SMove) (a : SMove),
    BondChain (xs ++ [m]) → xs.getLast? = some a → Bonds a m
  | [], _, _, h => by cases h
  | [x], a, h, ha => by
      simp only [List.getLast?_singleton, Option.some.injEq] at ha
      subst ha
      exact h.1
  | x :: y :: rest, a, h, ha => by
      rw [List.getLast?_cons_cons] at ha
      exact BondChain.last_bonds m (y :: rest) a h.2 ha

end Tile.Construction.Passes.Lift.PaintChain

namespace Tile.Construction.Passes.Lift.PaintChain.MoveMap

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

variable {L : Type} [DecidableEq L] {G : GluePhysics L}

end Tile.Construction.Passes.Lift.PaintChain.MoveMap

namespace Tile.Construction.Passes.Lift.PaintChain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

section Good

variable {L : Type} [DecidableEq L] (S : System 3 L)

end Good

end Tile.Construction.Passes.Lift.PaintChain



end

-- source: Tile.Construction.Platform.Platform
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Platform.Platform

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Family.Inventory.stock starInventory E N

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

theorem platform_glue : platform.glue = Tile.Construction.Platform.TileNumbering.glue := rfl

end Tile.Construction.Platform.Platform



end

end

-- source: Tile.Construction.Passes.Delay.DepositProbeTailBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem frozen_eq_frame (s : String) (j : Fin 4) :
    Tile.Construction.Frames.Frozen.label j s = Tile.Construction.Labels.SourceSpell.frame s j :=
        rfl

end Tile.Construction.Passes.Delay.DepositProbeTailBoundary



end

-- source: Tile.Construction.Passes.Lift.PaintLiftRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PaintLiftRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State step initial)

open Tile.Construction.Passes.Lift.Lft1Shear (shearMoves finalRouteKey)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey routePieceN resetStart nextLaunch)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Lift.Lift1J (Parity relabel relabelMove relabel_relabel tx t0Tile spellG final_reset_spell)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR GR MoveR spellWR baseR spellR spellGR tagR routeSys luTileR luE eT eLo eW eH headE allE routeM routeM_source mvS sh32 segG headM annotateR_mvS routeR txR TR LoR WR HR eT_ne mem_eT_head BR)

open Tile.Construction.Passes.Lift.PaintChain

noncomputable section

/-- A zero `x`-shift is the identity on local moves. -/
theorem txR_zero (m : MoveR) : txR (32 * (0 : ℤ)) m = m := by
  obtain ⟨q, t⟩ := m
  simp only [txR, mul_zero, add_zero]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The spelled local route is the spelled sheared blocks, then the LU stand-in. -/
theorem routeM_relabel (g : LR → String) (n : ℕ) :
    routeM (relabel g) n =
      (routeR n).map (relabelMove g) ++ [(P (-1, 18, 8), relabel g luTileR)] := by
  have hrm : ∀ (L : List MoveR), (L.map fun m => (m.1, relabel g m.2)) = L.map (relabelMove g) :=
    fun L => rfl
  have hT : eT.map (mvS (relabel g) (sh32 ((n : ℤ) - 1))) =
      (TR.map (txR (32 * (n : ℤ) - 32))).map (relabelMove g) := by
    rw [show (32 * (n : ℤ) - 32) = 32 * ((n : ℤ) - 1) by ring,
      show eT = Tile.Construction.Passes.Lift.Lift1RouteJ.annotateR (31, 1, 0) TR from rfl,
          annotateR_mvS, hrm]
  have hS : segG eLo eW (relabel g) n n =
      ((List.range n).reverse.flatMap fun i =>
        (LoR (decide (i + 1 = n)) ++ WR).map (txR (32 * (i : ℤ)))).map (relabelMove g) := by
    rw [List.map_flatMap]
    simp only [segG]
    congr 1
    funext i
    rw [List.map_append, List.map_append,
      show eLo (decide (i + 1 = n)) = Tile.Construction.Passes.Lift.Lift1RouteJ.annotateR (31, 8, 5)
          (LoR (decide (i + 1 = n)))
        from rfl,
      show eW = Tile.Construction.Passes.Lift.Lift1RouteJ.annotateR (30, 8, 5) WR from rfl,
          annotateR_mvS, annotateR_mvS,
      hrm, hrm, List.map_append]
  have hH : headM (relabel g) =
      HR.map (relabelMove g) ++ [(P (-1, 18, 8), relabel g luTileR)] := by
    simp only [headM, List.map_append, List.map_cons, List.map_nil]
    rw [show eH = Tile.Construction.Passes.Lift.Lift1RouteJ.annotateR (-1, 8, 5) HR from rfl,
        annotateR_mvS, hrm,
      List.map_congr_left (fun m _ => txR_zero m), List.map_id']
    rfl
  rw [routeM, hT, hS, hH, routeR, List.map_append, List.map_append]
  simp only [List.append_assoc]

/-- The source route with the LIFT_1 spelling is the spelled local route. -/
theorem routeM_spellR (p : Parity) (k : RouteKey) (n : ℕ) (hn : 1 ≤ n) :
    routeM (relabel (spellR p k)) n =
      shearMoves (routePieceN p k n) ++ [(P (-1, 18, 8), relabel (spellR p k) luTileR)] := by
  have hrel : (fun t => relabel spellGR (relabel (tagR p k) t)) = relabel (spellR p k) := by
    funext t
    rw [relabel_relabel]
    rfl
  have hs := routeM_source p k n hn
  rw [hrel] at hs
  exact hs

/-- The first move of the spelled local route: the tail's first entry at the
last station's frame. -/
theorem routeM_head {L' : Type} [DecidableEq L'] (M : PhysicalTile 3 LR → PhysicalTile 3 L')
    (n : ℕ) :
    (routeM M n).head? = some (mvS M (sh32 ((n : ℤ) - 1)) (headE eT)) := by
  cases h : eT with
  | nil => exact absurd h eT_ne
  | cons x xs => simp [routeM, h, headE]

/-- The sheared source route starts at the tail's first cell `(32 n - 1, 2, 0)`. -/
theorem route_head (p : Parity) (k : RouteKey) (n : ℕ) (hn : 1 ≤ n) :
    (shearMoves (routePieceN p k n)).head? =
      some (mvS (relabel (spellR p k)) (sh32 ((n : ℤ) - 1)) (headE eT)) := by
  have hh := routeM_head (relabel (spellR p k)) n
  rw [routeM_spellR p k n hn, List.head?_append] at hh
  cases hx : (shearMoves (routePieceN p k n)).head? with
  | none =>
      rw [hx] at hh
      simp only [Option.none_or, List.head?_cons, Option.some.injEq] at hh
      have hc := congrArg (fun m : SMove => m.1 1) hh
      simp [mvS, mem_eT_head, sh32, P] at hc
  | some m =>
      rw [hx] at hh
      simpa using hh

end

end Tile.Construction.Passes.Lift.PaintLiftRoute



end

-- source: Tile.Construction.Passes.Lift.PaintLiftPass
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PaintLiftPass

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State step initial)

open Tile.Construction.Passes.Lift.Lft1Shear (shearMoves shearedPass stationRun finalRouteKey)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey routePieceN nextLaunch)

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Lift.Lift1J (Parity relabel relabelMove tx t0Tile spellG spellG2 tag readerTileL liftDriver shearedPass_source)

open Tile.Construction.Passes.Lift.Lift1RouteJ (spellR luTileR eT headE mvS sh32)

open Tile.Construction.Passes.Lift.PaintChain

open Tile.Construction.Passes.Lift.PaintLiftStation

open Tile.Construction.Passes.Lift.PaintLiftRoute

noncomputable section

/-- A zero `x`-shift is the identity. -/
theorem tx_zero (m : SMove) : tx (32 * ((0 : ℕ) : ℤ)) m = m := by
  obtain ⟨q, t⟩ := m
  simp only [tx, Nat.cast_zero, mul_zero, add_zero]
  congr 1
  funext i
  fin_cases i <;> rfl

end

end Tile.Construction.Passes.Lift.PaintLiftPass



end

-- source: Tile.Construction.Passes.Lift.PaintLiftCopy
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PaintLiftCopy

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State step written initial)

open Tile.Construction.Passes.Lift.Lft1Shear (shearMoves finalRouteKey setFace)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey routePieceN resetStart)

open Tile.Construction.Passes.Lift.CopyFamily (Pass Mode identityState identity_step identity_written copySpell copyTile copyStationPiece orderedPass setLastLaunch)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Lift.Lift1J (Parity GLab globSys spellG spellG2 tag relabel relabelMove relabel_relabel ents exitCell exitTile t0Tile routeG allShapes readerTileL liftDriver tx shearMoves_tx lastOf stationPiece_ends final_reset_spell template_copy)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR spellWR baseR spellR luTileR eT headE mvS sh32 routeR TR txR Low mem_eT_head)

open Tile.Construction.Passes.Lift.PaintChain

open Tile.Construction.Passes.Lift.PaintLiftRoute (routeM_relabel routeM_head)

open Tile.Construction.Passes.Lift.PaintLiftRaw

open Tile.Construction.Passes.Lift.PaintLiftPass (copyLU tx_zero)

noncomputable section

theorem translateMove_zero (m : SMove) : translateMove (0 : Position 3) m = m := by
  obtain ⟨q, t⟩ := m
  simp only [translateMove, Prod.mk.injEq, and_true]
  funext i
  simp [Position.translate_apply]

/-- **The copy station is the LIFT_1 local station spelled by `spellG2`.** -/
theorem copy_station_spelled (p : Parity) (j : Pass) (mu : Mode) (b : Bool) :
    (ents p b (written identityState b)).map
        (fun en => (P en.c, relabel (spellG2 j mu ∘ tag p identityState b) en.t)) =
      Tile.Construction.Passes.Lift.CopyFamily.shearedStationPiece p j mu b := by
  have h := template_copy p j mu 0 b
  simp only [liftDriver] at h
  rw [List.map_congr_left (fun m _ => translateMove_zero m), List.map_id',
    List.map_congr_left (fun m _ => translateMove_zero m), List.map_id'] at h
  rw [← h]
  apply List.map_congr_left
  intro en _
  rw [relabel_relabel]

/-- Copy passes are always productive: the identity state has key `D`. -/
theorem identity_key : finalRouteKey identityState = some .D := by decide

/-- The reader LU's tag does not depend on the read bit. -/
theorem lu_tag_indep (p : Parity) (b : Bool) :
    relabel (tag p identityState b) (readerTileL false .lu) =
      relabel (tag p identityState false) (readerTileL false .lu) :=
  Tile.Construction.Passes.Lift.Lift1J.relabel_tag'_cur
      (Tile.Construction.Passes.Lift.Lift1J.readerTile_cur false .lu) p identityState b false _ _

/-- The copy station starts with the copy LU at `(-1, 1, 1)`. -/
theorem copy_station_head (p : Parity) (j : Pass) (mu : Mode) (b : Bool) :
    (Tile.Construction.Passes.Lift.CopyFamily.shearedStationPiece p j mu b).head? =
        some (P (-1, 1, 1), copyLU p j mu) := by
  obtain ⟨en, hh, hc, ht⟩ := (allShapes p b (written identityState b)).head
  rw [← copy_station_spelled, List.head?_map, hh, Option.map_some, hc, ht, ← relabel_relabel,
    lu_tag_indep]
  rfl

/-- The copy station list of a nonempty word starts with the copy LU. -/
theorem copyStationsAt_head (p : Parity) (j : Pass) (mu : Mode) (i : ℕ) (b : Bool)
    (w : List Bool) :
    (copyStationsAt p j mu i (b :: w)).head? =
      some (tx (32 * (i : ℤ)) (P (-1, 1, 1), copyLU p j mu)) := by
  show ((Tile.Construction.Passes.Lift.CopyFamily.shearedStationPiece p j mu b).map
      (tx (32 * (i : ℤ))) ++ _).head? = _
  rw [List.head?_append, List.head?_map, copy_station_head]
  rfl

/-- The LU stand-in of the next pass, with the copy spelling. -/
theorem copy_lu_spelled (p : Parity) (j : Pass) (mu : Mode) :
    relabel (spellWR (copyBase p j mu)) luTileR = fun e =>
      if e = zm then some (Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p j mu) else
                      none := by
  funext e
  simp only [luTileR, relabel]
  split_ifs <;> rfl

/-- The spelled sheared route, with its LU stand-in, for any spelling: head. -/
theorem route_head_gen (g : LR → String) (n : ℕ) :
    ((routeR n).map (relabelMove g) ++ [(P (-1, 18, 8), relabel g luTileR)]).head? =
      some (mvS (relabel g) (sh32 ((n : ℤ) - 1)) (headE eT)) := by
  rw [← routeM_relabel]
  exact routeM_head (relabel g) n

/-- The copy pass starts with the copy LU at `(-1, 1, 1)`. -/
theorem copy_pass_head (p : Parity) (j : Pass) (mu : Mode) (b : Bool) (w : List Bool) :
    (Tile.Construction.Passes.Lift.CopyFamily.shearedPass p j mu (b :: w)).head? =
        some (P (-1, 1, 1), copyLU p j mu) := by
  rw [copy_pass_eq p j mu (b :: w) (by simp), List.head?_append, copyStationsAt_head, tx_zero]
  rfl

section Lift3Launch

open Tile.Construction.Labels.StringReplaceCertificate

open Tile.Construction.Passes.Lift.Lft1Spelling (paritySpell northPortSpell)

end Lift3Launch

end

end Tile.Construction.Passes.Lift.PaintLiftCopy



end

-- source: Tile.Construction.Passes.Tdn.RouteJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.RouteJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1J (Pt relabel relabelMove)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR serialTileR serialPieceR tailPieceR tailForkTileR lowerPieceR westTileR westPieceR middleForkTileR headPieceR MoveR setFaceR)

section Shear

end Shear

section LocalCheck

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P nbr_P)

open Tile.Construction.Passes.Lift.Lift1J (P3 dirTo P_P3)

end LocalCheck

section RouteRef

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs)

open Tile.Construction.Passes.Lift.Lift1J (tileEqB)

end RouteRef

section BlockGood

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv P nbr_P blk GoodRoute GoodStep)

variable {L' : Type} [DecidableEq L']

end BlockGood

section Assemble

attribute [local irreducible] eT eLo eW eH luE TR LoR WR HR

open Tile.Construction.Passes.Out.BtermLiftJ (P blk GoodRoute)

variable {L' : Type} [DecidableEq L']

theorem sh32_zero : sh32 0 = 0 := by simp [sh32]

section Generic

variable (S : System 3 L') (M : PhysicalTile 3 LR → PhysicalTile 3 L')
  (lo : Bool → List EntR) (w h : List EntR) (lu : EntR) (n : ℕ)
  (hLo : ∀ f s, GoodRoute S (BR n) (P ((31, 8, 5) + s))
    ((lo f).map (mvS M s) ++ [mvS M s (headE w)]))
  (hWc : ∀ m : ℕ, 1 ≤ m → m < n → GoodRoute S (BR n) (P ((30, 8, 5) + sh32 (m : ℤ)))
    (w.map (mvS M (sh32 (m : ℤ))) ++ [mvS M (sh32 ((m : ℤ) - 1)) (headE (lo false))]))
  (hWl : GoodRoute S (BR n) (P ((30, 8, 5) + sh32 0))
      (w.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) (headE h)]))
  (hH : GoodRoute S (BR n) (P ((-1, 8, 5) + sh32 0))
      (h.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) lu]))
  (eLo : ∀ f, (lo f).getLast?.map EntR.c = some (30, 8, 5))
  (eWl : w.getLast?.map EntR.c = some (-1, 8, 5))
  (nW : w ≠ []) (nH : h ≠ []) (nLo : ∀ f, lo f ≠ [])

include hLo hWc hWl hH eLo eWl nW nH nLo

end Generic

end Assemble

section Geometry

open Tile.Construction.Passes.Out.BtermLiftJ (P)

attribute [local irreducible] cT cS cH

end Geometry

section RouteJ

open Tile.Construction.Passes.Out.BtermLiftJ (P)

variable {L' : Type} [DecidableEq L']

end RouteJ

section Roles

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints headPoints)

open Tile.Construction.Passes.Tdm.RouteOrder (tailRoles lowerFirstRoles lowerMiddleRoles westRoles headRoles firstBlock middleBlock routeRoleOrder expandRole shearedRoleOrder)

open Tile.Construction.Passes.Tdm.RouteFamily (Role)

open Tile.Construction.Passes.Tdm.RouteShear (ShearedRole Crossing)

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs)

theorem tileEqR_sound {t t' : PhysicalTile 3 LR} (h : tileEqR t t' = true) : t = t' := by
  funext e
  have := (List.all_eq_true.mp h) e (mem_dirs e)
  simpa using this

end Roles

section HeadCells

open Tile.Construction.Native.KeyParams (markerIdx)

open Tile.Construction.Native.KeyData (gateIdx)

theorem gateB_true : gateB = true := by decide +kernel

/-- **The gate (the last head role) is the last entry of the head block**, at
the local cell `(-1, 18, -7)`. -/
theorem gate_ent : ∃ en, eH.getLast? = some en ∧ en.c = (-1, 18, -7) ∧
    en.t = roleTileL (.base (.head gateIdx)) := by
  have h := gateB_true
  unfold gateB at h
  cases hl : eH.getLast? with
  | none => rw [hl] at h; exact absurd h (by simp)
  | some en =>
    rw [hl] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨en, rfl, h.1, tileEqR_sound h.2⟩

end HeadCells

section RouteRoles

open Tile.Construction.Passes.Tdm.RouteOrder (shearedRoleOrder)

variable {L' : Type} [DecidableEq L']

end RouteRoles

section Frame

open Tile.Construction.Family.FamNativeIntake (AffineFrame)

open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN tdnDriverS globSys t0Tile exitTile)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Driver (Driver)

open Tile.Construction.Passes.Choice (mapMoveR)

variable {L' : Type} [DecidableEq L'] {U : System 3 L'}

end Frame

end Tile.Construction.Passes.Tdn.RouteJ



end

-- source: Tile.Construction.Passes.Delay.DepositTravelBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositTravelBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

attribute [local irreducible] Tile.Construction.Travel.TrvControl.row
    Tile.Construction.Travel.TrvControl.stateName
  Tile.Construction.Travel.TrvControl.sourceStateName Tile.Construction.Travel.TrvControl.written
      Tile.Construction.Travel.TrvControl.step
  Tile.Construction.Travel.TrvSpelling.sourceStateName
      Tile.Construction.Travel.TrvSpelling.transitionTuple

theorem lo3_formula (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) :
    Tile.Construction.Travel.TrvSpelling.northPortSpell (.lo p s 3) =
      "c43-r1-north[north17[base,lo[" ++ loPayload p s ++ ",3]]]" := by
  dsimp only [Tile.Construction.Travel.TrvSpelling.northPortSpell,
      Tile.Construction.Travel.TrvSpelling.northBase,loPayload]
  rw [show "c43-r1-north[north17[base,lo[" =
    "c43-r1-north[north17[base," ++ "lo[" by decide]
  rw [show ",3]]]" = "," ++ "3" ++ "]" ++ "]]" by decide]
  rw [show toString (3 : Nat) = "3" by decide]
  simp only [String.append_assoc]

theorem initial_lo3 (μ : Mode) (p : Tile.Construction.Passes.Delay.Control.Parity) :
    Tile.Construction.Travel.TrvSpelling.northPortSpell
      (.lo p (Tile.Construction.Travel.TrvControl.initial (travelMode μ)) 3) =
      Tile.Construction.Family.F0DelayTagged.gateBase μ p := by
  have hc : Tile.Construction.Travel.TrvControl.sourceStateName
      (Tile.Construction.Travel.TrvControl.initial (travelMode μ)) =
      "TRV.H" ++ Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ := by
    cases μ with
    | D =>
      rw [travelMode,Tile.Construction.Travel.TrvControl.sourceStateName,
        Tile.Construction.Travel.TrvControl.stateName_initial_D,
            Tile.Construction.Travel.TrvControl.renderStateName]
      rfl
    | T =>
      rw [travelMode,Tile.Construction.Travel.TrvControl.sourceStateName,
        Tile.Construction.Travel.TrvControl.stateName_initial_T,
            Tile.Construction.Travel.TrvControl.renderStateName]
      rfl
  have hp : Tile.Construction.Travel.TrvSpelling.paritySpell p =
      Tile.Construction.Passes.Delay.WestSpelling.paritySpell p := by
    cases p <;> rfl
  rw [lo3_formula]
  unfold loPayload Tile.Construction.Travel.TrvSpelling.sourceStateName
      Tile.Construction.Family.F0DelayTagged.gateBase
  rw [hc,hp]
  rw [show ":kTRV.H" = ":k" ++ "TRV.H" by decide]
  simp only [String.append_assoc]

theorem plain_frame_tile (j : Fin 4) (t : PhysicalTile 3 String) :
    GlueLift.liftTile Tile.Construction.Family.F0TaggedCore.render
      ((Tile.Construction.Family.FrameAction.standard String).rotateTile j
        (GlueLift.liftTile (Tile.Construction.Family.FrameAction.tag0 String) t)) =
            Tile.Construction.Frames.Frozen.tile j t := by
  rw [Tile.Construction.Family.FrameAction.standard_rotateTile_tag0]
  funext e
  simp only [GlueLift.liftTile_apply,Option.map_map,Tile.Construction.Frames.Frozen.tile_apply]
  congr 1
  funext s
  change Tile.Construction.Family.F0DelayTagged.render (s,j) =
      Tile.Construction.Frames.Frozen.label j s
  rw [render_eq_frame,frozen_eq_frame]

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvReader

open Tile.Construction.Travel.TrvStore

open Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide

open Tile.Construction.Travel.TrvStation

open Tile.Construction.Passes.Delay.DepositPrefixForeign

open Tile.Construction.Travel.TrvRoute

end Tile.Construction.Passes.Delay.DepositTravelBoundary



end

-- source: Tile.Construction.Return.CdCoherence
section

open Tile.Construction.Return.RetNativeJ (rotP rotD retFrame claimPos)

set_option autoImplicit false

namespace Tile.Construction.Return.CdCoherence

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.CdNativeJ

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P)

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Native.QT (rhoPow)

open Tile.ATAM.R5Service (Macro)

/-- Station origins of the SELECT row: `origin j = (-32 j, 0, 0)`. -/
theorem origin_eq (Dt : Tile.Construction.Select.Select.Data) :
    ∀ j : ℕ, Dt.driver.origin j = ![-(32 * (j : ℤ)), 0, 0]
  | 0 => by
    funext i; fin_cases i <;> rfl
  | j + 1 => by
    show Position.translate (Tile.Construction.Select.Select.pos (-32) 0 0) (Dt.driver.origin j) = _
    rw [origin_eq Dt j]
    funext i
    fin_cases i <;> simp [Position.translate, Tile.Construction.Select.Select.pos] <;> ring

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode)

section Spelling

open Tile.Construction.Labels.CDprime

open Tile.Construction.Return.Generated (inventoryTileAt cprimeIn)

end Spelling

end Tile.Construction.Return.CdCoherence



end

-- source: Tile.Construction.Orientation.SelectInput
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectInput

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Native.SelectClassifier

open Tile.Construction.Labels.SelExhaustion

open Tile.Construction.Select.BondGraph

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows

/-- A generic list search finds its unique satisfying member. No concrete
list or decision table is evaluated. -/
theorem find_unique {α : Type*} (p : α → Bool) (e : α) :
    ∀ l : List α, e ∈ l → p e = true →
      (∀ a, p a = true → a = e) → l.find? p = some e := by
  intro l
  induction l with
  | nil => intro hm _ _; cases hm
  | cons a l ih =>
      intro hm hp hu
      cases hpa : p a with
      | false =>
          have hm' : e ∈ l := by
            rcases List.mem_cons.mp hm with he | he
            · subst a
              rw [hpa] at hp
              cases hp
            · exact he
          simpa [List.find?_cons, hpa] using ih hm' hp hu
      | true =>
          have he : a = e := hu a hpa
          subst a
          simp only [List.find?_cons, hp]

/-- The existing routeDirection search returns the actual unit direction.
Injectivity is a coordinate argument, not a finite shape computation. -/
theorem routeDirection_nbr (p : Position 3) (e : Direction 3) :
    routeDirection p (nbr p e) = e := by
  have hu : ∀ d : Direction 3, decide (nbr p d = nbr p e) = true → d = e := by
    intro d hd
    have heq : nbr p d = nbr p e := of_decide_eq_true hd
    apply Direction.step_injective
    funext axis
    have h := congrFun heq axis
    simp only [nbr, Position.translate_apply] at h
    omega
  have hf := find_unique (fun d : Direction 3 => decide (nbr p d = nbr p e)) e
    (directions 3) (mem_directions e) (by simp) hu
  unfold routeDirection
  rw [hf] <;> rfl

/-- The source route direction is characterized by any proved unit step. -/
theorem routeDirection_eq_of_nbr (p q : Position 3) (e : Direction 3)
    (h : nbr p e = q) : routeDirection p q = e := by
  rw [← h]
  exact routeDirection_nbr p e

end Tile.Construction.Orientation.SelectInput



end

-- source: Tile.Construction.Passes.Lift.Lft1RouteOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lft1RouteOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR GR EntR allE eT eLo eW eH annotateR tagR dirR recvR faces_all inFaceR inLabR spellR routeR txR TR LoR WR HR shearedRoute_eq luE)

open Tile.Construction.Passes.Lift.Lift1J (relabel relabelMove)

/-- The translation of a move keeps its tile. -/
theorem txR_snd (d : ℤ) (m : Tile.Construction.Passes.Lift.Lift1RouteJ.MoveR) : (txR d m).2 = m.2 :=
    rfl

theorem annotateR_tiles : ∀ (pr : Tile.Construction.Passes.Out.BtermLiftJ.Pt)
    (L : List Tile.Construction.Passes.Lift.Lift1RouteJ.MoveR),
    ∀ m ∈ L, ∃ en ∈ annotateR pr L, en.t = m.2
  | _, [], m, hm => by simp at hm
  | pr, a :: rest, m, hm => by
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨_, List.mem_cons_self, rfl⟩
    · obtain ⟨en, hen, he⟩ := annotateR_tiles _ rest m hm
      exact ⟨en, List.mem_cons_of_mem _ hen, he⟩

theorem annotateR_mem : ∀ (pr : Tile.Construction.Passes.Out.BtermLiftJ.Pt)
    (L : List Tile.Construction.Passes.Lift.Lift1RouteJ.MoveR),
    ∀ en ∈ annotateR pr L, ∃ m ∈ L, en.t = m.2
  | _, [], en, hen => by simp [annotateR] at hen
  | pr, a :: rest, en, hen => by
    rcases List.mem_cons.mp hen with rfl | hen
    · exact ⟨a, List.mem_cons_self, rfl⟩
    · obtain ⟨m, hm, he⟩ := annotateR_mem _ rest en hen
      exact ⟨m, List.mem_cons_of_mem _ hm, he⟩

end Tile.Construction.Passes.Lift.Lft1RouteOrient



end

-- source: Tile.Construction.Platform.Construction
section

set_option autoImplicit false

namespace Tile.Construction.Platform.Construction

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

open Tile.Construction.Model.Witness

open Tile.Construction.Native.CommitDecoder

open Tile.Construction.Seed.MacroSeedValid

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)
  (hseed : code.seed.length = 1) (scalePred : Nat) (decoder : List (Option Nat))

theorem simulator_glue : (simulator code hcode hseed scalePred decoder).glue =
    Tile.Construction.Platform.TileNumbering.glue := by
  change Tile.Construction.Platform.Platform.platform.glue =
      Tile.Construction.Platform.TileNumbering.glue
  exact Tile.Construction.Platform.Platform.platform_glue

end Tile.Construction.Platform.Construction



end

-- source: Tile.Construction.Passes.Out.OutgoingSource
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

theorem plainTile_eq (j : Fin 4) (t : PhysicalTile 3 String) :
    plainTile j t = Tile.Construction.Frames.Frozen.tile j t :=
  Tile.Construction.Passes.Delay.DepositTravelBoundary.plain_frame_tile j t

/-- Choice and deterministic sources use the same suffix-indexed pitch.
Only the origin recursion and the literal source shifts are unfolded. -/
theorem cbp_driver_origin_eq (side : Fin 4) (odd : Bool) (n : Nat) :
    (cbpData side odd).driver.origin n =
      (Tile.Construction.Passes.Delay.Driver.driver .D .even).origin n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change Position.translate (pos (-32) 0 0) ((cbpData side odd).driver.origin n) =
        Position.translate (pos (-32) 0 0)
            ((Tile.Construction.Passes.Delay.Driver.driver .D .even).origin n)
      exact congrArg (Position.translate (pos (-32) 0 0)) ih

theorem cbpStationOrigin_eq (side : Fin 4) (odd : Bool) (length column : Nat) :
    cbpStationOrigin side odd length column = columnOrigin length column := by
  simp only [cbpStationOrigin,columnOrigin,stationOrigin,cbp_driver_origin_eq]

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.Dispatch

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource.Dispatch

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticF

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

end Tile.Construction.Passes.Out.OutgoingSource.StaticF

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticReturn

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Passes.Out.OutgoingSource.StaticReturn

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Simulation

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

end Tile.Construction.Passes.Out.OutgoingSource.PaperStatic



end

-- source: Tile.Construction.Passes.Delay.Generation
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Generation

open Tile.Construction.Passes.Out.OutgoingSource

theorem bitRun_length {State : Type} (delta : State → Bool → Bool × State) :
    ∀ (s : State) (w : List Bool), (bitRun delta s w).1.length = w.length
  | _, [] => rfl
  | s, b :: w => by simp only [bitRun, List.length_cons, bitRun_length delta _ w]

theorem output_length (m : Engine) (w : List Bool) : (Engine.output m w).length = w.length :=
  bitRun_length _ _ _

end Tile.Construction.Passes.Delay.Generation



end

-- source: Tile.Construction.Orientation.Projection
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Projection

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Platform.Construction.simulator

/-- Positive R5 contact carries one common, nonblank physical label. -/
theorem positive_faces (u v : PhysicalTile 3 String) (e : Direction 3)
    (h : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw u v e) :
    ∃ label : String, u e = some label ∧ v e.opposite = some label := by
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (u e) (v e.opposite) at h
  obtain ⟨label,hu,hv,_⟩ := (GluePhysics.bond_pos_iff _ _ _).mp h
  exact ⟨label,hu,hv⟩

section Projection

variable {Source : Type}
    (sourceTile : Source → Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile)
  (sourcePred : Source → Direction 3)

end Projection

end Tile.Construction.Orientation.Projection



end

-- source: Tile.Construction.Invariant.ParentPresent
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.ParentPresent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

variable (htemp : code.temperature = 1)

include htemp

omit htemp in
/-- A raw parent which is a birth is that very occurrence. -/
theorem parentOf_node (raw : RawSkeleton history) {parent child : history.NonseedOccurrence}
    (h : ParentOf raw parent child) :
    (raw.parent child).atom.position = (history.placement parent).position ∧
      (raw.parent child).atom.tile = (history.placement parent).tile := by
  have hb := (raw.parent child).atom.bound
  unfold ParentOf at h
  rw [h] at hb
  change history.lookup (history.rank parent) = _ at hb
  rw [history.lookup_rank parent] at hb
  simp only [Option.some.injEq, Prod.mk.injEq] at hb
  exact ⟨hb.1.symm, hb.2.symm⟩

end

end Tile.Construction.Invariant.ParentPresent



end

-- source: Tile.Construction.Tower.PredCell
section

set_option autoImplicit false

namespace Tile.Construction.Tower.PredCell

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem lastCell_of_last {fallback : Position 3}
    {l : List Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (i : Fin l.length) (h : i.val + 1 = l.length) : lastCell fallback l = (l.get i).1 := by
  unfold lastCell
  rw [List.getLast?_eq_getElem?]
  have hi : l.length - 1 = i.val := by omega
  rw [hi, List.getElem?_eq_getElem i.isLt]
  rfl

theorem get_val_congr {α : Type} {l : List α} {i j : Fin l.length} (h : i.val = j.val) :
    l.get i = l.get j :=
  congrArg l.get (Fin.ext h)

theorem q6_lastCell (context : ReceiverContext code) (c c' : Fin context.original.bits.length)
    (h : c'.val = c.val) (i : Fin (context.q6Moves c).length)
    (hi : i.val + 1 = (context.q6Moves c).length) (fallback : Position 3) :
    lastCell fallback (context.q6Moves c') = ((context.q6Moves c).get i).1 := by
  obtain rfl : c' = c := Fin.ext h
  exact lastCell_of_last i hi

theorem probe_lastCell (context : ReceiverContext code) (r r' : Fin (context.height + 1))
    (h : r'.val = r.val) (i : Fin (context.probeMoves hcode hseed r).length)
    (hi : i.val + 1 = (context.probeMoves hcode hseed r).length) (fallback : Position 3) :
    lastCell fallback (context.probeMoves hcode hseed r') =
      ((context.probeMoves hcode hseed r).get i).1 := by
  obtain rfl : r' = r := Fin.ext h
  exact lastCell_of_last i hi

theorem reset_lastCell (context : ReceiverContext code) (r r' : Fin context.height)
    (h : r'.val = r.val) (i : Fin (context.resetMoves hcode hseed r).length)
    (hi : i.val + 1 = (context.resetMoves hcode hseed r).length) (fallback : Position 3) :
    lastCell fallback (context.resetMoves hcode hseed r') =
      ((context.resetMoves hcode hseed r).get i).1 := by
  obtain rfl : r' = r := Fin.ext h
  exact lastCell_of_last i hi

/-- **PC along a receiver edge.** -/
theorem receiver_edge_predCell {context : ReceiverContext code}
    {before after : ReceiverRole hcode hseed context} (h : ReceiverEdge before after) :
    before.move.1 = receiverPred context after := by
  cases h with
  | q6 c i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | q6Column c d i j column last first =>
    rw [receiverPred, dif_neg (by omega), dif_pos (by omega)]
    exact (q6_lastCell context c _ (by simp only; omega) i last _).symm
  | q6Chain c i j column last first =>
    rw [receiverPred, dif_neg (by omega), dif_pos (by omega)]
    exact (q6_lastCell context c _ (by simp only; omega) i last _).symm
  | chain i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | chainProbe i row j last zero first =>
    rw [receiverPred, dif_neg (by omega), dif_neg (by omega)]
    exact (lastCell_of_last i last).symm
  | probe row i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | probeReset row reset i j same last first =>
    rw [receiverPred, dif_neg (by omega)]
    exact (probe_lastCell context row _ (by simp only; omega) i last _).symm
  | reset row i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | resetProbe reset row i j next last first =>
    rw [receiverPred, dif_neg (by omega), dif_pos (by omega)]
    exact (reset_lastCell context reset _ (by simp only; omega) i last _).symm
  | probeApex row i apex terminal last first =>
    rw [receiverPred, dif_neg (by omega)]
    exact (probe_lastCell context row _ (by simp only; omega) i last _).symm
  | apex i j next =>
    rw [receiverPred, dif_pos (by omega)]
    have hij : (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin 55) = i := Fin.ext (by simp only; omega)
    rw [hij]
    rfl
  | claim i tip =>
    rw [receiverPred]
    have hi : i = (⟨54, by omega⟩ : Fin 55) := Fin.ext tip
    rw [hi]
    rfl
  | claimRet i first =>
    rw [receiverPred, dif_neg (by omega)]
    rfl
  | ret i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | retCd i j last first =>
    rw [receiverPred, dif_neg (by omega)]
    exact (lastCell_of_last i last).symm
  | cd i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))

/-- A list equality transports `get` at equal indices. -/
theorem get_congr_list {α : Type} {l l' : List α} (h : l = l') (i : Fin l.length)
    (j : Fin l'.length) (hij : i.val = j.val) : l.get i = l'.get j := by
  subst h
  exact congrArg _ (Fin.ext hij)

theorem getLast?_cons_ne {α : Type} (a : α) {l : List α} (hl : l ≠ []) :
    (a :: l).getLast? = l.getLast? := by
  cases l with
  | nil => exact absurd rfl hl
  | cons b l => rw [List.getLast?_cons_cons]

theorem elbow_ne_nil (b : Tile.Construction.Select.Select.Slot)
    (l : List Tile.Construction.Select.Select.Slot) :
    Tile.Construction.Passes.Cbp.Elbow.elbowSlots (b :: l) ≠ [] := by
  match l with
  | [] => simp [Tile.Construction.Passes.Cbp.Elbow.elbowSlots]
  | [c] => simp [Tile.Construction.Passes.Cbp.Elbow.elbowSlots]
  | c :: d :: rest =>
    rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots]
    split <;> simp

theorem cell_cons_last (rest : List Tile.Construction.Select.Select.Slot)
    (z z' : Tile.Construction.Select.Select.Slot)
    (h : z.1 = z'.1) :
    ((z :: rest).getLast?).map Prod.fst = ((z' :: rest).getLast?).map Prod.fst := by
  cases rest with
  | nil => simp [h]
  | cons r rs => rw [List.getLast?_cons_cons, List.getLast?_cons_cons]

/-- The elbow rewrite keeps the cell of the last slot. -/
theorem elbow_last_cell : ∀ xs : List Tile.Construction.Select.Select.Slot,
    ((Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs).getLast?).map Prod.fst =
        (xs.getLast?).map Prod.fst
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | a :: b :: c :: rest => by
    by_cases hit : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_pos hit, List.getLast?_cons_cons,
        List.getLast?_cons_cons,
        List.getLast?_cons_cons, List.getLast?_cons_cons]
      exact cell_cons_last rest _ _ rfl
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_neg hit,
        getLast?_cons_ne a (elbow_ne_nil b (c :: rest)),
        List.getLast?_cons_cons]
      exact elbow_last_cell (b :: c :: rest)

/-- **Every installed CBP shape ends at the fork `(31,1,0)`**: the eight checked
`Data.WF.last` certificates, through the elbow rewrite for odd parity. -/
theorem cbp_last_slot (side : Fin 4) (odd b bp : Bool) :
    (((Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).slots b bp).getLast?).map
        Prod.fst =
      some (Tile.Checker.TreeStock.pos 31 1 0) := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.cbpData
  cases odd with
  | false =>
    simp only [Bool.false_eq_true, if_false]
    fin_cases side
    · exact Tile.Construction.Select.Select.BF.data_last b bp
    · exact Tile.Construction.Select.Select.BF1e.data_last b bp
    · exact Tile.Construction.Select.Select.BF2e.data_last b bp
    · exact Tile.Construction.Select.Select.BF3e.data_last b bp
  | true =>
    simp only [if_true]
    change ((Tile.Construction.Passes.Cbp.Elbow.elbowSlots _).getLast?).map Prod.fst = _
    rw [elbow_last_cell]
    fin_cases side
    · exact Tile.Construction.Select.Select.BF0o.data_last b bp
    · exact Tile.Construction.Select.Select.BF1o.data_last b bp
    · exact Tile.Construction.Select.Select.BF2o.data_last b bp
    · exact Tile.Construction.Select.Select.BF3o.data_last b bp

theorem cell_of_last {α : Type} {l : List (Position 3 × α)} {p : Position 3}
    (hl : (l.getLast?).map Prod.fst = some p) (k : Nat) (hk : k + 1 = l.length) :
    (l[k]'(Nat.lt_of_lt_of_eq (Nat.lt_succ_self k) hk)).1 = p := by
  rw [List.getLast?_eq_getElem?] at hl
  have hk' : l.length - 1 = k := by omega
  rw [hk', List.getElem?_eq_getElem (by omega)] at hl
  simpa using hl

theorem cbp_driver_origin (side : Fin 4) (odd : Bool) (n : Nat) :
    (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).driver.origin n =
      Tile.Checker.TreeStock.pos (-32 * (n : Int)) 0 0 := by
  induction n with
  | zero =>
    change (0 : Position 3) = Tile.Checker.TreeStock.pos (-32 * (0 : Int)) 0 0
    funext axis
    fin_cases axis <;> simp [Tile.Checker.TreeStock.pos]
  | succ n ih =>
    change Position.translate (Tile.Construction.Select.Select.pos (-32) 0 0)
      ((Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).driver.origin n) = _
    rw [ih]
    funext axis
    fin_cases axis <;>
      simp [Position.translate, Tile.Checker.TreeStock.pos,
          Tile.Construction.Select.Select.pos] <;> omega

/-- The CBP station origin of column `c < len` is `(32c,0,0)`. -/
theorem cbpStationOrigin_val (side : Fin 4) (odd : Bool) (len c : Nat) (hc : c < len) :
    Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len c =
      Tile.Checker.TreeStock.pos (32 * (c : Int)) 0 0 := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin, cbp_driver_origin]
  funext axis
  fin_cases axis <;> simp [Position.translate, Tile.Checker.TreeStock.pos] <;> omega

/-- The fork of column `c` is the predecessor of the next column's LU. -/
theorem cbp_next_column_cell (side : Fin 4) (odd : Bool) (len c : Nat) (hc : c + 1 < len) :
    Position.translate (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len c)
        (Tile.Checker.TreeStock.pos 31 1 0) =
      Position.translate (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len
          (c + 1))
        (Tile.Checker.TreeStock.pos (-1) 1 0) := by
  rw [cbpStationOrigin_val side odd len c (by omega),
    cbpStationOrigin_val side odd len (c + 1) hc]
  funext axis
  fin_cases axis <;> simp [Position.translate, Tile.Checker.TreeStock.pos] <;> omega

theorem cbpStationOrigin_zero (side : Fin 4) (odd : Bool) (len : Nat) :
    Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len 0 = 0 := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin, Nat.sub_zero]
  funext axis
  simp [Position.translate]

theorem shift_place (f : Tile.Construction.Passes.Out.OutgoingSource.NativeFrame)
    (v u : Position 3) :
    (f.shift v).place u = f.place (v + u) := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.NativeFrame.shift
      Tile.Construction.Passes.Out.OutgoingSource.NativeFrame.place
  rw [QuarterTurn.rotatePosition_add]
  simp only [Position.translate]
  abel

theorem station_position (r : SelectStationRole) :
    r.position = r.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin r.side r.odd r.word.bits.length
          r.column.val)
      ((slotsOf r)[r.slot.val]'r.slot.isLt).1) := by
  dsimp only [SelectStationRole.position, SelectStationRole.localPosition,
    SelectStationRole.station,
        Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.localPosition,
    Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceSlot, slotsOf]

theorem cbp_pred_succ (r : Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole)
    (h : 0 < r.slot.val) :
    r.predecessorPosition =
      (((Tile.Construction.Passes.Out.OutgoingSource.cbpData r.side r.odd).slots r.row.b
          r.row.bp)[r.slot.val - 1]'
        (Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.slot.isLt)).1 := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.predecessorPosition
  rw [dif_neg (by omega)]

theorem cbp_pred_zero (r : Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole)
    (h : r.slot.val = 0) :
    r.predecessorPosition = Tile.Checker.TreeStock.pos (-1) 1 0 := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.predecessorPosition
  rw [dif_pos h]

theorem station_pred_succ (r : SelectStationRole) (h : 0 < r.slot.val) :
    r.predecessorPosition = r.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin r.side r.odd r.word.bits.length
          r.column.val)
      ((slotsOf r)[r.slot.val - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.slot.isLt)).1) := by
  show r.frame.place (Position.translate _ r.station.predecessorPosition) = _
  rw [cbp_pred_succ r.station h]
  rfl

theorem station_pred_zero (r : SelectStationRole) (h : r.slot.val = 0) :
    r.predecessorPosition = r.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin r.side r.odd r.word.bits.length
          r.column.val)
      (Tile.Checker.TreeStock.pos (-1) 1 0)) := by
  show r.frame.place (Position.translate _ r.station.predecessorPosition) = _
  rw [cbp_pred_zero r.station h]

theorem sourcePrefix_cell (r : SelectStationRole) (k : Nat) (hk : k ≤ r.slot.val) :
    (r.sourcePrefix[k]?).map Prod.fst = some (r.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin r.side r.odd r.word.bits.length
          r.column.val)
      ((slotsOf r)[k]'(Nat.lt_of_le_of_lt hk r.slot.isLt)).1)) := by
  have hlt : k < (slotsOf r).length := Nat.lt_of_le_of_lt hk r.slot.isLt
  unfold SelectStationRole.sourcePrefix
  simp only
  rw [List.getElem?_map, List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hlt]
  rfl

/-- PC along a serial SELECT station edge. -/
theorem select_serial_predCell (before after : SelectStationRole)
    (word : before.word = after.word) (side : before.side = after.side)
    (odd : before.odd = after.odd) (frame : before.frame = after.frame)
    (column : before.column.val = after.column.val) (row : before.trace.row = after.trace.row)
    (next : after.slot.val = before.slot.val + 1) :
    before.position = after.predecessorPosition := by
  rw [station_position, station_pred_succ after (by omega), column, frame]
  have hl : slotsOf before = slotsOf after := by
    simp only [slotsOf]; rw [row, side, odd]
  have hget := get_congr_list hl before.slot
    ⟨after.slot.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) after.slot.isLt⟩ (by simp only; omega)
  have hw : before.word.bits.length = after.word.bits.length := by rw [word]
  have e1 : Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin before.side before.odd
      before.word.bits.length =
      Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin after.side after.odd
          after.word.bits.length := by
    rw [side, odd, hw]
  have e2 := congrArg Prod.fst hget
  simp only [List.get_eq_getElem] at e2
  exact congrArg₂ (fun o x => after.frame.place (Position.translate (o after.column.val) x)) e1 e2

/-- PC along a pending SELECT refinement. -/
theorem select_pending_predCell (before after : SelectStationRole)
    (refinement : before.PendingRefinement after)
    (next : after.slot.val = before.slot.val + 1) :
    before.position = after.predecessorPosition := by
  obtain ⟨word, side, odd, frame, column, -, -, -, hprefix⟩ := refinement
  have h1 := sourcePrefix_cell before before.slot.val le_rfl
  have h2 := sourcePrefix_cell after before.slot.val (by omega)
  rw [hprefix, List.getElem?_take_of_lt (by omega), h2] at h1
  rw [station_position, station_pred_succ after (by omega)]
  have hidx : after.slot.val - 1 = before.slot.val := by omega
  simp only [hidx]
  exact (Option.some.inj h1).symm

/-- PC along a SELECT next-column edge. -/
theorem select_nextColumn_predCell (before after : SelectStationRole)
    (word : before.word = after.word) (side : before.side = after.side)
    (odd : before.odd = after.odd) (frame : before.frame = after.frame)
    (last : before.slot.val + 1 = (slotsOf before).length)
    (first : after.slot.val = 0) (column : after.column.val = before.column.val + 1) :
    before.position = after.predecessorPosition := by
  rw [station_position, station_pred_zero after first,
    cell_of_last (cbp_last_slot before.side before.odd _ _) before.slot.val last, frame]
  have hw : before.word.bits.length = after.word.bits.length := by rw [word]
  have hlen : before.column.val + 1 < before.word.bits.length := by
    have := after.column.isLt
    omega
  have e1 : Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin before.side before.odd
      before.word.bits.length =
      Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin after.side after.odd
          after.word.bits.length := by
    rw [side, odd, hw]
  rw [cbp_next_column_cell before.side before.odd _ _ hlen, e1, column]

/-- PC along the SELECT station → extra fork. -/
theorem select_reset_predCell (before : SelectStationRole) (after : SelectReturnRole)
    (edge : SelectStationToReturn before after) :
    before.position = after.predecessorPosition := by
  obtain ⟨word, side, odd, frame, column, -, -, -, last, extra, index⟩ := edge
  rw [station_position, cell_of_last (cbp_last_slot before.side before.odd _ _) before.slot.val
      last]
  have hp : after.predecessorPosition = after.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin after.word.bits.length
          (after.word.bits.length - 1))
      (Tile.Checker.TreeStock.pos 31 1 0)) := by
    unfold SelectReturnRole.predecessorPosition SelectReturnRole.predecessorLocal
    rw [dif_pos index, if_pos extra]
  rw [hp, frame, Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq]
  have hw : before.word.bits.length = after.word.bits.length := by rw [word]
  have hc : before.column.val = after.word.bits.length - 1 := by
    rw [column]; have := after.exit.final; omega
  rw [hc, hw]

/-- The moves of a SELECT return role depend only on its exit row, column, key and extra flag. -/
theorem return_moves_eq (a b : SelectReturnRole) (word : a.word = b.word)
    (side : a.side = b.side) (odd : a.odd = b.odd)
    (column : a.exit.column.val = b.exit.column.val) (row : a.exit.trace.row = b.exit.trace.row)
    (key : a.exit.key = b.exit.key) (extra : a.extra = b.extra) : a.moves = b.moves := by
  unfold SelectReturnRole.moves
      Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.extraMoves
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.returnMoves
  rw [extra, column, row, key]
  have hw : a.word.bits.length = b.word.bits.length := by rw [word]
  rw [hw, side, odd]

/-- The return head piece ends at `(0,18,0)`. -/
theorem headPiece_last :
    (Tile.Construction.Passes.Out.BtermLiftJ.headPiece.getLast?).map Prod.fst =
        some ((0, 18, 0) : Tile.Construction.Passes.Out.BtermLiftJ.Pt) := by
  rfl

theorem bodyM_last (m : Nat) :
    ((Tile.Construction.Passes.Out.BtermLiftJ.bodyM m).getLast?).map Prod.fst =
      some (Tile.Checker.TreeStock.pos (-1) 18 0) := by
  have hne : Tile.Construction.Passes.Out.BtermLiftJ.headPiece ≠ [] := by
    intro h
    have := headPiece_last
    rw [h] at this
    cases this
  unfold Tile.Construction.Passes.Out.BtermLiftJ.bodyM
  rw [List.getLast?_append_of_ne_nil _ (by simp [hne]),
    List.getLast?_append_of_ne_nil _ (by simp [hne]),
    List.getLast?_append_of_ne_nil _ (by simp [hne]), List.getLast?_map]
  revert hne
  generalize hp : Tile.Construction.Passes.Out.BtermLiftJ.headPiece.getLast? = o
  intro _
  have := headPiece_last
  rw [hp] at this
  cases o with
  | none => cases this
  | some x =>
    simp only [Option.map_some, Option.some.injEq] at this ⊢
    simp only [Tile.Construction.Passes.Out.BtermLiftJ.toMove,
        Tile.Construction.Passes.Out.BtermLiftJ.P, Tile.Construction.Passes.Out.BtermLiftJ.sh, this]
    funext axis
    fin_cases axis <;> simp [Tile.Checker.TreeStock.pos]

theorem return_position (r : SelectReturnRole) :
    r.position = r.frame.place ((r.moves[r.index.val]'r.index.isLt).1) := rfl

theorem getElem_congr_list {α : Type} {l l' : List α} (h : l = l') {i j : Nat} (hij : i = j)
    (hi : i < l.length) (hj : j < l'.length) : l[i] = l'[j] := by
  subst h
  subst hij
  rfl

/-- PC along a SELECT return edge. -/
theorem select_return_predCell (before after : SelectReturnRole)
    (edge : SelectReturnEdge before after) :
    before.position = after.predecessorPosition := by
  obtain ⟨word, side, odd, frame, column, row, key, -, -, step⟩ := edge
  simp only [SelectReturnRole.predecessorPosition, SelectReturnRole.predecessorLocal]
  rcases step with ⟨extra, next⟩ | ⟨bextra, aextra, blast, first⟩
  · rw [dif_neg (by omega), return_position, frame, List.get_eq_getElem]
    have hm := return_moves_eq before after word side odd column row key extra
    exact congrArg (fun x => after.frame.place x.1)
      (getElem_congr_list hm (i := before.index.val) (j := after.index.val - 1) (by omega) _ _)
  · rw [dif_pos first, if_neg (by simp [aextra]), return_position, frame]
    have hm : before.moves = before.exit.extraMoves := by
      unfold SelectReturnRole.moves; exact if_pos bextra
    have hl : before.exit.extraMoves.length = 1 := by
      simp [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.extraMoves]
    have hi : before.index.val = 0 := by
      have := blast.trans (congrArg List.length hm)
      omega
    refine (congrArg (fun x => after.frame.place x.1)
      (getElem_congr_list hm hi before.index.isLt (by omega))).trans ?_
    simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.extraMoves,
        List.getElem_cons_zero,
      Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq]
    have hw : before.word.bits.length = after.word.bits.length := by rw [word]
    have hc : before.exit.column.val = after.word.bits.length - 1 := by
      rw [column]; have := after.exit.final; omega
    rw [hc, hw]

/-- PC along the SELECT return → dispatch seam. -/
theorem select_dispatch_predCell (before : SelectReturnRole)
    (after : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence)
    (root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root)
        (phase : Fin (root.content.n + 1))
    (column : Fin (root.phaseWord phase.val).bits.length)
    (trace : Tile.Construction.Passes.Out.OutgoingSource.CbpColumn root.side
        (root.phaseParity phase.val)
      (root.phaseStart phase.val) (root.phaseWord phase.val).bits column)
    (piece : after.source = .cbpStation root phase column trace) (body : before.extra = false)
    (last : before.index.val + 1 = before.moves.length) (frame : root.frame = before.frame)
    (phaseZero : phase.val = 0) (columnZero : column.val = 0) (first : after.index.val = 0) :
    before.position = after.predecessorPosition := by
  have hm : before.moves = before.exit.returnMoves := by
    unfold SelectReturnRole.moves; exact if_neg (by simp [body])
  have hlast : (before.exit.returnMoves.getLast?).map Prod.fst =
      some (Tile.Checker.TreeStock.pos (-1) 18 0) := by
    unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.returnMoves
    rw [List.getLast?_map, ← bodyM_last (before.word.bits.length - 1)]
    cases (Tile.Construction.Passes.Out.BtermLiftJ.bodyM
        (before.word.bits.length - 1)).getLast? <;> rfl
  have last' := last.trans (congrArg List.length hm)
  rw [return_position]
  have e := getElem_congr_list hm (i := before.index.val) (j := before.index.val) rfl
    before.index.isLt (by omega)
  refine (congrArg (fun x => before.frame.place x.1) e).trans ?_
  refine (congrArg before.frame.place (cell_of_last hlast before.index.val last')).trans ?_
  simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.predecessorPosition,
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.predecessorLocal,
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.frame]
  rw [dif_pos first, piece]
  simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourcePiece.producer,
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourcePiece.frame,
        Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.phaseFrame]
  rw [columnZero, cbpStationOrigin_zero, phaseZero, shift_place, frame]
  congr 1
  funext axis
  fin_cases axis <;> simp [Position.translate, Tile.Checker.TreeStock.pos]

/-- **Lemma PC** (paper §1.2): along every native source edge, the parent's source cell is
the child's predecessor cell.  Only the two cross-family seams are hypotheses. -/
theorem edge_predCell (hcd : CdSelectSeam code hcode hseed) (htdn : TdnGateSeam code)
    {ref : Tile.Construction.Passes.Out.OutgoingSource.EntryRef}
        {s₀ s : AuthSource code hcode hseed}
    (h : AuthSourceEdge ref s₀ s) : s₀.move.1 = s.predCell := by
  cases h with
  | receiver context before after edge => exact receiver_edge_predCell edge
  | receiverSelect context index after last word side parity frame column first =>
    show ((context.cdMoves hcode hseed).get index).1 = after.predecessorPosition
    rw [hcd context index last, station_pred_zero after first, frame, column,
      cbpStationOrigin_zero]
    congr 1
    funext axis
    simp [Position.translate]
  | selectStation before after oldChoice newChoice edge choice =>
    show before.position = after.predecessorPosition
    cases edge with
    | serial word side odd frame column row control written next =>
      exact select_serial_predCell before after word side odd frame column row next
    | pending refinement next => exact select_pending_predCell before after refinement next
    | nextColumn word side odd frame last first column control written =>
      exact select_nextColumn_predCell before after word side odd frame last first column
  | selectReset before after choice edge => exact select_reset_predCell before after edge
  | selectReturn before after choice edge => exact select_return_predCell before after edge
  | selectDispatch before choice after root phase column trace piece body last word sender job
      version anchor side parity frame phaseZero columnZero first pending =>
    exact select_dispatch_predCell before after root phase column trace piece body last frame
      phaseZero columnZero first
  | dispatch before after edge => exact edge.position
  | dispatchOutgoing before after edge => exact edge.position
  | outgoing before after edge => exact edge.position
  | outgoingReceiver before context column index target last gate firstColumn first =>
    show before.position = receiverPred (hcode := hcode) (hseed := hseed) context (.q6 column index)
    rw [receiverPred, dif_neg (by omega), dif_neg (by omega)]
    exact htdn before context target last

/-- **PC at the seed entry**: an `Initial` source is a receiver source whose predecessor
cell is its context's gate cell. -/
theorem initial_predCell {par self : Tile.Construction.Passes.Out.OutgoingSource.EntryRef}
    {s : AuthSource code hcode hseed} (h : s.Initial par self) :
    ∃ (context : ReceiverContext code) (role : ReceiverRole hcode hseed context),
      s = .receiver context role ∧ s.predCell = context.gatePosition := by
  cases s with
  | receiver context role =>
    cases role with
    | q6 c i =>
      obtain ⟨_, _, _, _, _, _, _, _, hc, hi⟩ := h
      refine ⟨context, .q6 c i, rfl, ?_⟩
      show receiverPred (hcode := hcode) (hseed := hseed) context (.q6 c i) = _
      rw [receiverPred, dif_neg (by omega), dif_neg (by omega)]
    | _ => exact False.elim h
  | _ => exact False.elim h

end

end Tile.Construction.Tower.PredCell



end

-- source: Tile.Construction.Tower.PredSeams
section

set_option autoImplicit false

namespace Tile.Construction.Tower.PredSeams

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Checker.TreeStock (pos)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem getElem_of_getLast? {α : Type} (l : List α) (i : Nat) (hi : i < l.length)
    (hlast : i + 1 = l.length) {m : α} (h : l.getLast? = some m) : l[i] = m := by
  rw [List.getLast?_eq_getElem?] at h
  have e : l.length - 1 = i := by omega
  rw [e, List.getElem?_eq_getElem hi] at h
  exact Option.some.inj h

theorem getLast?_append_of {α : Type} (l l' : List α) {m : α} (h : l'.getLast? = some m) :
    (l ++ l').getLast? = some m := by
  rw [List.getLast?_append, h]
  rfl

/-- **LanePlace.** The context's first frame places every point at its lane cell. -/
theorem firstFrame_place (c : ReceiverContext code) (v : Position 3) :
    c.firstFrame.place v = c.place v := by
  have h := Tile.Construction.Family.FamNativeIntake.laneCell_translate code.tiles.length
    (Tile.Construction.Model.ServiceInstallLayout.incoming c.receiver c.side) v 0
  have hv : Position.translate v (0 : Position 3) = v := by
    simp [Position.translate]
  rw [hv] at h
  show Position.translate (c.place 0) (QuarterTurn.rotatePosition
      (Tile.Construction.Native.QT.rhoPow c.turn.val) v) =
    Tile.Construction.Intake.Lane.laneCell code.tiles.length
        (Tile.Construction.Model.ServiceInstallLayout.incoming c.receiver c.side) v
  rw [h]
  unfold Tile.Construction.Family.FamNativeIntake.laneRot
  simp only [Position.translate]
  exact add_comm _ _

theorem frame_shift_place (f : NativeFrame) (a b : Position 3) :
    (f.shift a).place b = f.place (a + b) := by
  simp only [NativeFrame.shift, NativeFrame.place, Position.translate,
    QuarterTurn.rotatePosition_add]
  abel

/-- The last move of a TDN route is its gate at local `(-1,18,-7)`. -/
theorem tdnRoute_last (w : WordVersion) (pass : Fin 12) (p : Bool) (j : Fin 4) :
    ∃ t, ((SourcePiece.tdnRoute w pass p).moves j).getLast? = some (pos (-1) 18 (-7), t) := by
  obtain ⟨en, hen, hc, -⟩ := Tile.Construction.Passes.Tdn.RouteJ.gate_ent
  refine ⟨plainTile j ((GlueLift.liftTile (Tile.Construction.Passes.Tdn.RouteJ.spellT pass p))
      en.t), ?_⟩
  simp only [SourcePiece.moves, Tile.Construction.Passes.Tdn.RouteJ.routeBody, List.getLast?_map]
  rw [getLast?_append_of _ _ (getLast?_append_of _ _ (by rw [List.getLast?_map, hen]; rfl))]
  simp only [Option.map_some, Tile.Construction.Passes.Tdn.RouteJ.mvS, hc,
      Tile.Construction.Passes.Tdn.RouteJ.sh32_zero, add_zero]
  rfl

/-- **TdnGateSeam** (static, proved). -/
theorem tdnGateSeam : Tile.Construction.Tower.PredCell.TdnGateSeam code := by
  intro before context htarget hlast
  obtain ⟨w, pass, p, hpiece, hframe⟩ := handoff_q6_frame htarget
  have hloc : before.localMove.1 = pos (-1) 18 (-7) := by
    obtain ⟨t, ht⟩ : ∃ t, (before.source.moves before.frame.turn).getLast? =
        some (pos (-1) 18 (-7), t) := by
      rw [hpiece]; exact tdnRoute_last w pass p before.frame.turn
    unfold Occurrence.localMove
    rw [getElem_of_getLast? _ _ before.index.isLt hlast ht]
  show before.frame.place before.localMove.1 = context.place (pos (-1) 1 0)
  rw [hloc, ← firstFrame_place, hframe, frame_shift_place]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The C′/D′ frame is affine with linear part the SELECT frame's quarter turn. -/
theorem cdPlace_eq_select (context : ReceiverContext code) (v : Position 3) :
    context.cdPlace hcode hseed v = (context.selectFrame hcode hseed).place v := by
  have hlin := (context.retFrame hcode hseed).lin v (Tile.Construction.Return.CdNativeJ.cdOff
      context.cdWidth)
  have h0 : context.cdPlace hcode hseed 0 =
      (context.retFrame hcode hseed).ρ (Tile.Construction.Return.CdNativeJ.cdOff
          context.cdWidth) := by
    unfold ReceiverContext.cdPlace
    congr 1
    simp [Position.translate]
  have hcomm : Position.translate (Tile.Construction.Return.CdNativeJ.cdOff context.cdWidth) v =
      Position.translate v (Tile.Construction.Return.CdNativeJ.cdOff context.cdWidth) := by
    simp only [Position.translate]; exact add_comm _ _
  show (context.retFrame hcode hseed).ρ
      (Position.translate (Tile.Construction.Return.CdNativeJ.cdOff context.cdWidth) v) =
    Position.translate (context.cdPlace hcode hseed 0)
      (QuarterTurn.rotatePosition (Tile.Construction.Native.QT.rhoPow (2 + context.side).val) v)
  rw [hcomm, hlin, h0, Position.translate, Position.translate]
  rw [add_comm]
  congr 1
  show Tile.Construction.Return.RetNativeJ.rotP 2 context.side v = _
  unfold Tile.Construction.Return.RetNativeJ.rotP
  generalize context.side = s
  fin_cases s <;> funext i <;> fin_cases i <;>
    simp [Tile.Construction.Native.QT.rhoPow, Tile.Construction.Native.QT.rho,
        Tile.Construction.Native.QT.comp, QuarterTurn.rotatePosition] <;> ring

/-- The last CD move is the B_GATE at `cdPlace (-1,1,0)`. -/
theorem cdMoves_last (context : ReceiverContext code) :
    ∃ t, (context.cdMoves hcode hseed).getLast? =
      some (context.cdPlace hcode hseed (pos (-1) 1 0), t) := by
  unfold ReceiverContext.cdMoves
  simp only [Tile.Construction.Return.CdNativeJ.cdFullJ, List.map_append, List.map_cons,
      List.map_nil]
  refine ⟨_, getLast?_append_of _ _ rfl⟩

/-- **CdSelectSeam** (static, proved). -/
theorem cdSelectSeam : Tile.Construction.Tower.PredCell.CdSelectSeam code hcode hseed := by
  intro context index hlast
  obtain ⟨t, ht⟩ := cdMoves_last (hcode := hcode) (hseed := hseed) context
  have h := getElem_of_getLast? _ _ index.isLt hlast ht
  rw [List.get_eq_getElem, h, ← cdPlace_eq_select]

/-- **Lemma PC with no premise.** -/
theorem edge_predCell' {ref : Tile.Construction.Passes.Out.OutgoingSource.EntryRef}
    {s₀ s : AuthSource code hcode hseed}
    (h : AuthSourceEdge ref s₀ s) : s₀.move.1 = s.predCell :=
  Tile.Construction.Tower.PredCell.edge_predCell cdSelectSeam tdnGateSeam h

end

end Tile.Construction.Tower.PredSeams



end

-- source: Tile.Construction.Tower.BlockedOccupied
section

set_option autoImplicit false

namespace Tile.Construction.Tower.BlockedOccupied

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.PredCell

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem mem_take_map {α β : Type} {l : List α} {g : α → β} {i : Nat} {q : β}
    (h : q ∈ (l.take i).map g) : ∃ (k : Nat) (hk : k < l.length), k < i ∧ g l[k] = q := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
  obtain ⟨k, hk, rfl⟩ := List.mem_take_iff_getElem.mp ha
  exact ⟨k, by omega, by omega, rfl⟩

theorem take_map_mem {α β : Type} {l : List α} {g : α → β} {i k : Nat} (hk : k < l.length)
    (hki : k < i) : g l[k] ∈ (l.take i).map g :=
  List.mem_map.mpr ⟨l[k], List.mem_take_iff_getElem.mpr ⟨k, by omega, rfl⟩, rfl⟩

/-- One step of a prefix: a cell of the first `i+1` entries is among the first `i` or is
entry `i`. -/
theorem prefix_step {α β : Type} {l : List α} {g : α → β} {i : Nat} (hi : i < l.length) {q : β}
    (h : q ∈ (l.take (i+1)).map g) : q ∈ (l.take i).map g ∨ q = g l[i] := by
  obtain ⟨k, hk, hki, rfl⟩ := mem_take_map h
  rcases Nat.lt_or_ge k i with hlt | hge
  · exact Or.inl (take_map_mem hk hlt)
  · have : k = i := by omega
    subst this
    exact Or.inr rfl

theorem take_zero_map {α β : Type} {l : List α} {g : α → β} {q : β}
    (h : q ∈ (l.take 0).map g) : False := by
  simp at h

theorem cellsBefore_step {l : List StringMove} {i j : Nat} (hi : i < l.length) (hj : j = i + 1)
    {q : Position 3} (h : q ∈ cellsBefore l j) : q ∈ cellsBefore l i ∨ q = l[i].1 := by
  subst hj
  exact prefix_step hi h

theorem cellsBefore_zero {l : List StringMove} {j : Nat} (hj : j = 0) {q : Position 3}
    (h : q ∈ cellsBefore l j) : False := by
  subst hj
  exact take_zero_map h

theorem mem_q6_earlier (context : ReceiverContext code) (c : Fin context.original.bits.length)
    {q : Position 3}
    (h : q ∈ ((List.finRange context.original.bits.length).filter
      (fun d => decide (d.val < c.val))).flatMap (fun d => (context.q6Moves d).map Prod.fst)) :
    ∃ d : Fin context.original.bits.length, d.val < c.val ∧ q ∈
        (context.q6Moves d).map Prod.fst := by
  obtain ⟨d, hd, hq⟩ := List.mem_flatMap.mp h
  refine ⟨d, ?_, hq⟩
  have := (List.mem_filter.mp hd).2
  simpa using this

theorem q6_earlier_mem (context : ReceiverContext code) (c d : Fin context.original.bits.length)
    (hd : d.val < c.val) {q : Position 3} (hq : q ∈ (context.q6Moves d).map Prod.fst) :
    q ∈ ((List.finRange context.original.bits.length).filter
      (fun d => decide (d.val < c.val))).flatMap (fun d => (context.q6Moves d).map Prod.fst) :=
  List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr ⟨List.mem_finRange d, by simpa using hd⟩, hq⟩

theorem mem_apex_earlier (context : ReceiverContext code) (j : Nat) {q : Position 3}
    (h : q ∈ ((List.finRange 55).filter (fun k => decide (k.val < j))).map
      (fun k => (context.apexMove hcode hseed k).1)) :
    ∃ k : Fin 55, k.val < j ∧ (context.apexMove hcode hseed k).1 = q := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
  exact ⟨k, by simpa using (List.mem_filter.mp hk).2, rfl⟩

theorem apex_earlier_mem (context : ReceiverContext code) (j : Nat) (k : Fin 55) (hk : k.val < j) :
    (context.apexMove hcode hseed k).1 ∈ ((List.finRange 55).filter
        (fun k => decide (k.val < j))).map
      (fun k => (context.apexMove hcode hseed k).1) :=
  List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨List.mem_finRange k, by simpa using hk⟩, rfl⟩

/-- **Prior step along a receiver edge.** -/
theorem receiver_prior_step {context : ReceiverContext code}
    {before after : ReceiverRole hcode hseed context} (h : ReceiverEdge before after)
    {q : Position 3} (hq : q ∈ receiverPrior context after) :
    q ∈ receiverPrior context before ∨ q = before.move.1 := by
  cases h with
  | q6 c i j next =>
    simp only [receiverPrior] at hq ⊢
    rcases List.mem_append.mp hq with hq | hq
    · exact Or.inl (List.mem_append_left _ hq)
    · rcases cellsBefore_step i.isLt next hq with hq | hq
      · exact Or.inl (List.mem_append_right _ hq)
      · exact Or.inr hq
  | q6Column c d i j column last first =>
    simp only [receiverPrior] at hq ⊢
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨e, he, hqe⟩ := mem_q6_earlier context d hq
      rcases Nat.lt_or_ge e.val c.val with hlt | hge
      · exact Or.inl (List.mem_append_left _ (q6_earlier_mem context c e hlt hqe))
      · obtain rfl : e = c := Fin.ext (by omega)
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hqe
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
        rcases Nat.lt_or_ge k i.val with hki | hki
        · exact Or.inl (List.mem_append_right _ (take_map_mem hk hki))
        · have : k = i.val := by omega
          subst this
          exact Or.inr rfl
    · exact (cellsBefore_zero first hq).elim
  | q6Chain c i j column last first => exact (cellsBefore_zero first hq).elim
  | chain i j next => exact cellsBefore_step i.isLt next hq
  | chainProbe i row j last zero first => exact (cellsBefore_zero first hq).elim
  | probe row i j next => exact cellsBefore_step i.isLt next hq
  | probeReset row reset i j same last first => exact (cellsBefore_zero first hq).elim
  | reset row i j next => exact cellsBefore_step i.isLt next hq
  | resetProbe reset row i j next last first => exact (cellsBefore_zero first hq).elim
  | probeApex row i apex terminal last first =>
    simp only [receiverPrior] at hq
    obtain ⟨k, hk, -⟩ := mem_apex_earlier context apex.val hq
    omega
  | apex i j next =>
    simp only [receiverPrior] at hq ⊢
    obtain ⟨k, hk, rfl⟩ := mem_apex_earlier context j.val hq
    rcases Nat.lt_or_ge k.val i.val with hki | hki
    · exact Or.inl (apex_earlier_mem context i.val k hki)
    · obtain rfl : k = i := Fin.ext (by omega)
      exact Or.inr rfl
  | claim i tip =>
    simp only [receiverPrior] at hq ⊢
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hq
    rcases Nat.lt_or_ge k.val i.val with hki | hki
    · exact Or.inl (apex_earlier_mem context i.val k hki)
    · obtain rfl : k = i := Fin.ext (by have := k.isLt; omega)
      exact Or.inr rfl
  | claimRet i first => exact (cellsBefore_zero first hq).elim
  | ret i j next => exact cellsBefore_step i.isLt next hq
  | retCd i j last first => exact (cellsBefore_zero first hq).elim
  | cd i j next => exact cellsBefore_step i.isLt next hq

theorem station_prior (r : SelectStationRole) :
    (r.sourcePrefix.take r.slot.val).map Prod.fst =
      selPre r.side r.odd r.frame r.word.bits.length r.column.val r.trace.row r.slot.val := by
  unfold SelectStationRole.sourcePrefix selPre
  rw [← List.map_take, List.take_take, Nat.min_eq_left (Nat.le_succ _), List.map_map]
  rfl

theorem station_full (r : SelectStationRole) :
    r.sourcePrefix.map Prod.fst =
      selPre r.side r.odd r.frame r.word.bits.length r.column.val r.trace.row (r.slot.val+1) := by
  unfold SelectStationRole.sourcePrefix selPre
  rw [List.map_map]
  rfl

theorem station_position (r : SelectStationRole) :
    r.position = r.frame.place (Position.translate
      (cbpStationOrigin r.side r.odd r.word.bits.length r.column.val)
      (((cbpData r.side r.odd).slots r.trace.row.b r.trace.row.bp)[r.slot.val]'r.slot.isLt).1) := by
  simp only [SelectStationRole.position, SelectStationRole.localPosition, SelectStationRole.station,
    CbpStationRole.localPosition, CbpStationRole.sourceSlot]

/-- The SELECT prior step at `slot+1` of the same parameters. -/
theorem selPre_step (r : SelectStationRole) {q : Position 3}
    (h : q ∈ selPre r.side r.odd r.frame r.word.bits.length r.column.val r.trace.row
      (r.slot.val+1)) :
    q ∈ (r.sourcePrefix.take r.slot.val).map Prod.fst ∨ q = r.position := by
  rw [station_prior]
  unfold selPre at h ⊢
  rcases prefix_step r.slot.isLt h with h | h
  · exact Or.inl h
  · exact Or.inr (h.trans (station_position r).symm)

/-- `selPre_step` with the parameters given by equalities (no dependent rewriting). -/
theorem selPre_step' (r : SelectStationRole) {side : Fin 4} {odd : Bool} {frame : NativeFrame}
    {len col : Nat} {row : Tile.Construction.Select.Select.Row}
    (hs : r.side = side) (ho : r.odd = odd) (hf : r.frame = frame)
    (hl : r.word.bits.length = len) (hc : r.column.val = col) (hr : r.trace.row = row)
    {q : Position 3} (h : q ∈ selPre side odd frame len col row (r.slot.val+1)) :
    q ∈ (r.sourcePrefix.take r.slot.val).map Prod.fst ∨ q = r.position := by
  subst hs ho hf hl hc hr
  exact selPre_step r h

theorem moves_cells (r : SelectReturnRole) :
    r.moves.map Prod.fst = retCells r.side r.odd r.word.bits.length r.exit.column.val r.extra := by
  unfold SelectReturnRole.moves retCells
  split_ifs
  · simp [Dispatch.CbpExit.extraMoves]
  · simp [Dispatch.CbpExit.returnMoves, List.map_map, Function.comp_def]

theorem extra_place (r : SelectReturnRole) :
    (r.exit.extraMoves.map fun m => r.frame.place m.1) =
      [r.frame.place (Position.translate
        (cbpStationOrigin r.side r.odd r.word.bits.length r.exit.column.val)
        (Tile.Checker.TreeStock.pos 31 2 0))] := by
  simp only [Dispatch.CbpExit.extraMoves, List.map_cons, List.map_nil]

theorem moves_place (r : SelectReturnRole) (k : Nat) :
    ((r.moves.take k).map fun m => r.frame.place m.1) =
      ((retCells r.side r.odd r.word.bits.length r.exit.column.val r.extra).take k).map
        r.frame.place := by
  rw [← moves_cells, ← List.map_take, List.map_map]
  rfl

/-- The prior cells of a return role in parameter form. -/
theorem return_prior (r : SelectReturnRole) (choice : EntryRef) :
    (AuthSource.selectReturn (code := code) (hcode := hcode) (hseed := hseed) r choice).prior =
      retPrior r.side r.odd r.frame r.word.bits.length r.exit.column.val r.extra r.index.val := by
  show (if r.extra then [] else r.exit.extraMoves.map fun m => r.frame.place m.1) ++
      ((r.moves.take r.index.val).map fun m => r.frame.place m.1) = _
  rw [extra_place, moves_place]
  rfl

theorem getElem_of_map_eq {α β : Type} {l : List (α × β)} {c : List α} (e : l.map Prod.fst = c)
    (i : Nat) (hi : i < c.length) (hl : i < l.length) :
    c.get ⟨i, hi⟩ = (l.get ⟨i, hl⟩).1 := by
  subst e
  simp

theorem retCells_length (r : SelectReturnRole) :
    r.index.val < (retCells r.side r.odd r.word.bits.length r.exit.column.val r.extra).length := by
  rw [← moves_cells, List.length_map]
  exact r.index.isLt

theorem return_position' (r : SelectReturnRole) :
    r.position = r.frame.place
      ((retCells r.side r.odd r.word.bits.length r.exit.column.val r.extra)[r.index.val]'
        (retCells_length r)) := by
  have h := getElem_of_map_eq (moves_cells r) r.index.val (retCells_length r) r.index.isLt
  rw [List.get_eq_getElem] at h
  rw [h]
  rfl

theorem getElem_singleton_of {α : Type} {l : List α} {x : α} (hl : l = [x]) (i : Nat)
    (hi : i < l.length) : l[i] = x := by
  subst hl
  simp

/-- **The return prior step**, with parameters given by equalities. -/
theorem ret_prior_step (r : SelectReturnRole) {side : Fin 4} {odd : Bool} {frame : NativeFrame}
    {len col : Nat} (hs : r.side = side) (ho : r.odd = odd) (hf : r.frame = frame)
    (hl : r.word.bits.length = len) (hc : r.exit.column.val = col) {extra : Bool} {k : Nat}
    (hstep : (r.extra = extra ∧ k = r.index.val+1) ∨
      (r.extra = true ∧ extra = false ∧ r.index.val+1 = r.moves.length ∧ k = 0))
    {q : Position 3} (h : q ∈ retPrior side odd frame len col extra k) :
    q ∈ retPrior r.side r.odd r.frame r.word.bits.length r.exit.column.val r.extra r.index.val ∨
      q = r.position := by
  subst hs ho hf hl hc
  rcases hstep with ⟨hx, hk⟩ | ⟨hb, hx, -, hk⟩
  · subst hx hk
    unfold retPrior at h ⊢
    rcases List.mem_append.mp h with h | h
    · exact Or.inl (List.mem_append_left _ h)
    · rcases prefix_step (retCells_length r) h with h | h
      · exact Or.inl (List.mem_append_right _ h)
      · exact Or.inr (h.trans (return_position' r).symm)
  · subst hx hk
    right
    simp only [retPrior, Bool.false_eq_true, ↓reduceIte, List.take_zero, List.map_nil,
      List.append_nil, List.mem_singleton] at h
    rw [h, return_position' r]
    congr 1
    refine (getElem_singleton_of ?_ _ _).symm
    rw [hb]
    rfl

theorem retPrior_nil {side : Fin 4} {odd : Bool} {frame : NativeFrame} {len col : Nat}
    {extra : Bool} {k : Nat} (he : extra = true) (hk : k = 0) {q : Position 3}
    (h : q ∈ retPrior side odd frame len col extra k) : False := by
  subst he hk
  simp [retPrior] at h

theorem pieces_step {l l' : List StringMove} {F F' : NativeFrame} {i j : Nat} (hi : i < l.length)
    (hj : j = i + 1) (htake : l'.take j = l.take (i+1)) (hF : F' = F) {q : Position 3}
    (h : q ∈ (l'.take j).map fun m => F'.place m.1) :
    q ∈ (l.take i).map (fun m => F.place m.1) ∨ q = F.place l[i].1 := by
  rw [htake, hF] at h
  exact prefix_step hi h

theorem dispatch_pending {parent child : Dispatch.Occurrence}
    (h : Dispatch.PendingRefinement parent child) :
    parent.frame = child.frame ∧ parent.source.moves.take (parent.index.val+1) =
      child.source.moves.take (parent.index.val+1) := by
  unfold Dispatch.PendingRefinement at h
  unfold Dispatch.Occurrence.frame
  split at h
  next root phase c before root' phase' c' after hp hc =>
    obtain ⟨hr, hph, -, -, -, -, ht⟩ := h
    refine ⟨?_, ht⟩
    rw [hp, hc]
    subst hr
    show root.phaseFrame phase.val = root.phaseFrame phase'.val
    rw [hph]
  · exact h.elim

theorem fanBranch_first {parent child : Dispatch.Occurrence} (h : Dispatch.FanBranch parent child) :
    child.index.val = 0 := by
  unfold Dispatch.FanBranch at h
  split at h
  · exact h.2.1
  · exact h.elim

theorem outgoingJoin_first {parent : Dispatch.Occurrence} {child : Occurrence}
    (h : Dispatch.OutgoingJoin parent child) : child.index.val = 0 := by
  unfold Dispatch.OutgoingJoin at h
  split at h
  · exact h.2.2.2.2.1
  · exact h.elim

theorem outgoing_pending {parent child : Occurrence} (h : PendingRefinement parent child) :
    (parent.source.moves parent.frame.turn).take (parent.index.val+1) =
      (child.source.moves child.frame.turn).take (parent.index.val+1) := by
  unfold PendingRefinement at h
  split at h
  · exact h.2.2.2.2.2.2.2
  · exact h.elim

theorem dispatch_prior_step {before after : Dispatch.Occurrence}
    (h : Dispatch.SourceSuccessor before after) {q : Position 3}
    (hq : q ∈ (AuthSource.dispatch (code := code) (hcode := hcode) (hseed := hseed) after).prior) :
    q ∈ (AuthSource.dispatch (code := code) (hcode := hcode) (hseed := hseed) before).prior ∨
      q = before.position := by
  change q ∈ (after.source.moves.take after.index.val).map (fun m => after.frame.place m.1) at hq
  change q ∈ (before.source.moves.take before.index.val).map (fun m => before.frame.place m.1) ∨
    q = before.frame.place (before.source.moves[before.index.val]'before.index.isLt).1
  rcases h.graph with ⟨source, index, -⟩ | ⟨index, refine, -⟩ | ⟨-, -, first, -⟩ | ⟨branch⟩
  · refine pieces_step before.index.isLt index ?_ ?_ hq
    · rw [index, ← source]
    · unfold Dispatch.Occurrence.frame; rw [source]
  · obtain ⟨hF, htake⟩ := dispatch_pending refine
    exact pieces_step before.index.isLt index (index ▸ htake.symm) hF.symm hq
  · rw [first] at hq; exact (take_zero_map hq).elim
  · rw [fanBranch_first branch] at hq
    exact (take_zero_map hq).elim

theorem outgoing_prior_step {before after : Occurrence} (h : SourceSuccessor before after)
    {q : Position 3}
    (hq : q ∈ (AuthSource.outgoing (code := code) (hcode := hcode) (hseed := hseed) after).prior) :
    q ∈ (AuthSource.outgoing (code := code) (hcode := hcode) (hseed := hseed) before).prior ∨
      q = before.position := by
  change q ∈ ((after.source.moves after.frame.turn).take after.index.val).map
    (fun m => after.frame.place m.1) at hq
  change q ∈ ((before.source.moves before.frame.turn).take before.index.val).map
    (fun m => before.frame.place m.1) ∨
    q = before.frame.place ((before.source.moves before.frame.turn)[before.index.val]'
      before.index.isLt).1
  rcases h.graph with ⟨source, frame, index, -⟩ | ⟨frame, index, refine, -⟩ |
      ⟨-, -, -, first, -⟩ | ⟨-, -, first, -⟩
  · refine pieces_step before.index.isLt index ?_ frame.symm hq
    rw [index, ← source, ← frame]
  · exact pieces_step before.index.isLt index (index ▸ (outgoing_pending refine).symm)
      frame.symm hq
  · rw [first] at hq; exact (take_zero_map hq).elim
  · rw [first] at hq; exact (take_zero_map hq).elim

/-- **Prior step.** Along every source edge `s₀ → s`, a source-earlier cell of `s` is a
source-earlier cell of `s₀` or the cell of `s₀`. -/
theorem prior_step {ref : EntryRef} {s₀ s : AuthSource code hcode hseed}
    (h : AuthSourceEdge ref s₀ s) {q : Position 3} (hq : q ∈ s.prior) :
    q ∈ s₀.prior ∨ q = s₀.move.1 := by
  cases h with
  | receiver context before after edge => exact receiver_prior_step edge hq
  | receiverSelect context index after last word side parity frame column first =>
    change q ∈ (after.sourcePrefix.take after.slot.val).map Prod.fst at hq
    rw [first] at hq
    exact (take_zero_map hq).elim
  | selectStation before after oldChoice newChoice edge choice =>
    change q ∈ (after.sourcePrefix.take after.slot.val).map Prod.fst at hq
    change q ∈ (before.sourcePrefix.take before.slot.val).map Prod.fst ∨ q = before.position
    rcases edge with ⟨word, side, odd, frame, column, row, -, -, next⟩ | ⟨refinement, next⟩ |
      ⟨-, -, -, -, -, first, -, -, -⟩
    · rw [station_prior, next] at hq
      exact selPre_step' before side odd frame (congrArg (fun w => w.bits.length) word) column
        row hq
    · rw [next, ← refinement.2.2.2.2.2.2.2.2, station_full] at hq
      exact selPre_step before hq
    · rw [first] at hq
      exact (take_zero_map hq).elim
  | selectReset before after choice edge =>
    rw [return_prior] at hq
    exact (retPrior_nil edge.2.2.2.2.2.2.2.2.2.1 edge.2.2.2.2.2.2.2.2.2.2 hq).elim
  | selectReturn before after choice edge =>
    obtain ⟨word, side, odd, frame, column, -, -, -, -, hstep⟩ := edge
    rw [return_prior] at hq
    change q ∈ (AuthSource.selectReturn (code := code) (hcode := hcode) (hseed := hseed)
      before choice).prior ∨ q = before.position
    rw [return_prior]
    refine ret_prior_step before side odd frame (congrArg (fun w => w.bits.length) word) column
      ?_ hq
    rcases hstep with ⟨hx, hk⟩ | ⟨hb, ha, hlast, hk⟩
    · exact Or.inl ⟨hx, hk⟩
    · exact Or.inr ⟨hb, ha, hlast, hk⟩
  | selectDispatch before choice after root phase column trace piece body last word sender job
      version anchor side parity frame phaseZero columnZero first pending =>
    change q ∈ (after.source.moves.take after.index.val).map (fun m => after.frame.place m.1) at hq
    rw [first] at hq
    exact (take_zero_map hq).elim
  | dispatch before after edge => exact dispatch_prior_step edge hq
  | dispatchOutgoing before after edge =>
    change q ∈ ((after.source.moves after.frame.turn).take after.index.val).map
      (fun m => after.frame.place m.1) at hq
    rw [outgoingJoin_first edge.graph] at hq
    exact (take_zero_map hq).elim
  | outgoing before after edge => exact outgoing_prior_step edge hq
  | outgoingReceiver before context column index target last gate firstColumn first =>
    change q ∈ receiverPrior (hcode := hcode) (hseed := hseed) context (.q6 column index) at hq
    simp only [receiverPrior] at hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨d, hd, -⟩ := mem_q6_earlier context column hq
      omega
    · exact (cellsBefore_zero first hq).elim

/-- **SeedGate.** The seed Q6 first frame places the local gate `(-1,1,0)` at the seed gate
position of the same branch. -/
theorem seed_gate (b : Fin 4) :
    (seedQ6FirstFrame code hseed b).place (Tile.Checker.TreeStock.pos (-1) 1 0) =
      seedQ6GatePosition code hseed b := by
  unfold seedQ6FirstFrame seedQ6GatePosition Tile.Construction.Seed.MacroSeedDecode.placeR5
      Tile.Construction.Seed.Columns.gateCell
  simp only [NativeFrame.place]
  funext i
  fin_cases b <;> fin_cases i <;>
    simp [Position.translate, Tile.Construction.Seed.MacroSeedCensus.rho,
        Tile.Construction.Seed.MacroSeedLane.sideIdx, Tile.Construction.Native.QT.rhoPow,
        Tile.Construction.Native.QT.rho,
      Tile.Construction.Native.QT.comp, QuarterTurn.rotatePosition, Tile.Checker.TreeStock.pos,
          Matrix.vecHead,
      Matrix.vecTail, Tile.Construction.Seed.Columns.pos,
          Tile.Construction.Seed.MacroSeedCensus.pos] <;> ring

/-- An `Initial` source has no source-earlier cell. -/
theorem initial_prior {par self : EntryRef} {s : AuthSource code hcode hseed}
    (h : s.Initial par self) {q : Position 3} (hq : q ∈ s.prior) : False := by
  cases s with
  | receiver context role =>
    cases role with
    | q6 column index =>
      obtain ⟨-, -, -, -, -, -, -, -, hc, hi⟩ := h
      change q ∈ receiverPrior (hcode := hcode) (hseed := hseed) context (.q6 column index) at hq
      simp only [receiverPrior] at hq
      rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨d, hd, -⟩ := mem_q6_earlier context column hq
        omega
      · exact cellsBefore_zero hi hq
    | _ => exact (h : False).elim
  | _ => exact (h : False).elim

/-- An `Initial` source's predecessor cell is the seed gate of its anchor. -/
theorem initial_gate {par self : EntryRef} {s : AuthSource code hcode hseed}
    (h : s.Initial par self) :
    ∃ anchor : SeedQ6Anchor code hcode hseed,
      s.predCell = seedQ6GatePosition code hseed anchor.branch := by
  obtain ⟨context, role, hs, hpred⟩ := initial_predCell h
  subst hs
  cases role with
  | q6 column index =>
    obtain ⟨anchor, -, -, -, hframe, -⟩ := h
    refine ⟨anchor, ?_⟩
    rw [hpred]
    unfold ReceiverContext.gatePosition
    rw [← Tile.Construction.Tower.PredSeams.firstFrame_place, hframe, seed_gate]
  | _ => exact (h : False).elim

/-- Every recipe of a need is sited at the need: its writer's cell is the need cell, or the
need cell is a seed cell. -/
theorem recipe_site {target : Stage code} {need : Need}
    (r : Recipe code hcode hseed target need) :
    (∃ s, r.writer = some s ∧ s.move.1 = need.position) ∨
      ∃ tile, (simulator code hcode hseed).seed need.position = some tile := by
  cases r with
  | receiver context phase need writer allowed site => exact Or.inl ⟨_, rfl, site⟩
  | selectReceiver context data need writer allowed word side parity frame site =>
    exact Or.inl ⟨_, rfl, site⟩
  | incoming context phase need allowed gate writer target last gateRef sameSource frame site =>
    exact Or.inl ⟨_, rfl, site⟩
  | seed context phase need allowed anchor word receiver side frame gate tile present =>
    right
    refine ⟨tile, ?_⟩
    unfold Tile.Construction.Prefix.DecoderWitness.FullAtomAt at present
    exact present
  | dispatchPrevious root phase need writer previous site => exact Or.inl ⟨_, rfl, site⟩
  | selectPhaseZero root phase need zero final choice writer allowed word owner side parity frame
      body last site => exact Or.inl ⟨_, rfl, site⟩
  | fanOutgoing context frame need gate writer root live bay source word kind nativeFrame allowed
      site => exact Or.inl ⟨_, rfl, site⟩
  | outgoing context frame need gate writer target last sameSource sameFrame site =>
    exact Or.inl ⟨_, rfl, site⟩
  | delayFinal context frame need gate writer run deposit source target last allowed writerFrame
      site => exact Or.inl ⟨_, rfl, site⟩

section Tower

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

theorem node_move {c : history.NonseedOccurrence} (reg : AuthRegistration history c) :
    reg.source.move.1 = (history.placement c).position :=
  congrArg Prod.fst reg.node_eq

/-- An occurrence of smaller rank is placed in every finite past. -/
theorem placed_present {a c : history.NonseedOccurrence} (h : history.rank a < history.rank c)
    (past : history.FinitePast c) :
    past.state.1 (history.placement a).position = some (history.placement a).tile := by
  obtain ⟨state, prun⟩ := past
  exact prun.final_value_of_mem (simulator code hcode hseed)
    (Tile.Construction.Tower.KeptHistory.placement_mem_placementsBefore history (a := a) (b := c) h)

/-- Seed cells are occupied in every finite past. -/
theorem seed_present {c : history.NonseedOccurrence} (past : history.FinitePast c)
    {x : Position 3} {t : TileType 3 (GluePort String)}
    (h : (simulator code hcode hseed).seed x = some t) : past.state.1 x = some t := by
  obtain ⟨state, prun⟩ := past
  exact prun.isSubconfiguration (simulator code hcode hseed) x t h

/-- **PriorCellsEarlier** (the source analysis §6.2). On the corrected tower, every source-earlier
cell of a registered occurrence `p` is the cell of an occurrence of smaller rank. -/
theorem prior_cells_earlier {raw : RawSkeleton history} {N : Nat} (T : Tower raw N) :
    ∀ (k : Nat) (p : history.NonseedOccurrence) (hp : history.rank p < N),
      history.rank p = k → ∀ q ∈ (T.1 p hp).source.prior,
        ∃ a : history.NonseedOccurrence, history.rank a < history.rank p ∧
          (history.placement a).position = q := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro p hp hk q hq
    obtain ⟨-, ⟨-, hseedC, hbirthC⟩, -, -⟩ := T.2 p hp
    cases href : (raw.parent p).atom.ref with
    | seed a => exact (initial_prior (hseedC a href) hq).elim
    | birth m =>
      obtain ⟨par, hpp, -, he⟩ := hbirthC m href
      rcases prior_step he hq with h | h
      · obtain ⟨a, ha, hpos⟩ := ih (history.rank par) (hk ▸ hpp) par (lt_trans hpp hp) rfl q h
        exact ⟨a, lt_trans ha hpp, hpos⟩
      · exact ⟨par, hpp, (node_move _).symm.trans h.symm⟩

/-- **Lemma M** (`docs/r5-sender-fibre-proof.md` §2.3, the source analysis §6.2). On the corrected
tower, every blocked cell of a registered occurrence `p` is occupied in every finite past of every
later occurrence `c`. -/
theorem blk_occupied {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (p c : history.NonseedOccurrence) (hp : history.rank p < N)
    (hpc : history.rank p < history.rank c) (past : history.FinitePast c) (q : Position 3)
    (hq : q ∈ (T.1 p hp).source.Blk) : past.state.1 q ≠ none := by
  have occ : ∀ a : history.NonseedOccurrence, history.rank a < history.rank c →
      past.state.1 (history.placement a).position ≠ none := by
    intro a ha
    rw [placed_present ha past]
    exact Option.some_ne_none _
  have seedocc : ∀ x t, (simulator code hcode hseed).seed x = some t → past.state.1 x ≠ none := by
    intro x t h
    rw [seed_present past h]
    exact Option.some_ne_none _
  obtain ⟨-, ⟨-, hseedC, hbirthC⟩, -, hmat⟩ := T.2 p hp
  unfold AuthSource.Blk at hq
  rcases List.mem_cons.mp hq with hq | hq
  · subst hq
    cases href : (raw.parent p).atom.ref with
    | seed a =>
      obtain ⟨anchor, hg⟩ := initial_gate (hseedC a href)
      rw [hg]
      exact seedocc _ _ anchor.gate_present
    | birth m =>
      obtain ⟨par, hpp, -, he⟩ := hbirthC m href
      rw [← Tile.Construction.Tower.PredSeams.edge_predCell' he, node_move]
      exact occ par (lt_trans hpp hpc)
  rcases List.mem_append.mp hq with hq | hq
  · cases hst : stage (T.1 p hp).source with
    | none =>
      rw [hst] at hq
      simp at hq
    | some target =>
      rw [hst] at hq
      simp only [Option.elim] at hq
      obtain ⟨need, hneed, rfl⟩ := List.mem_map.mp hq
      obtain ⟨i, rfl⟩ := List.get_of_mem hneed
      obtain ⟨mp⟩ := hmat target hst
      rcases recipe_site (mp.recipe i) with ⟨s, hw, hsite⟩ | ⟨tile, hseedp⟩
      · have w := (mp.realized i).writer s hw
        rw [← hsite, ← w.source_eq, node_move]
        exact occ w.occurrence
          (lt_of_lt_of_le w.earlier (le_trans mp.at_or_before (le_of_lt hpc)))
      · exact seedocc _ _ hseedp
  · obtain ⟨a, ha, rfl⟩ := prior_cells_earlier T _ p hp rfl q hq
    exact occ a (lt_trans ha hpc)

end Tower

end

end Tile.Construction.Tower.BlockedOccupied



end

-- source: Tile.Construction.Take.Address
section

set_option autoImplicit false

namespace Tile.Construction.Take.Address

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (bindingSet)

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

/-- The station origin of column `col` of a CBP row is `(32 col, 0, 0)`. -/
theorem cbpStationOrigin_eq (side : Fin 4) (odd : Bool) (len col : Nat) (h : col < len) :
    Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len col =
        ![32 * (col : ℤ), 0, 0] := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin
  dsimp only
  rw [Tile.Construction.Return.CdCoherence.origin_eq,
      Tile.Construction.Return.CdCoherence.origin_eq]
  funext i
  fin_cases i <;> simp [Position.translate] <;> omega

variable {code : CanonicalTargetCode 2} (hcode : code.Valid) (hseed : code.seed.length = 1)

end Tile.Construction.Take.Address



end

-- source: Tile.Construction.Prefix.StationRoute
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StationRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.StationSupport

open Tile.Construction.Family.OwnedSource (SL occAtG)

theorem nbr_dir_inj {p : Position 3} {d d' : Direction 3} (h : nbr p d = nbr p d') : d = d' := by
  apply Direction.step_injective
  have h' : d.step + p = d'.step + p := h
  exact add_right_cancel h'

end Tile.Construction.Prefix.StationRoute



end

-- source: Tile.Construction.Dispatch.Cube
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Dispatch.Cube

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece)

open Tile.Construction.Dispatch.Anchor (AnchoredRoot)

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render recsFrom recSyms segsOf segSyms flagSyms cbSyms preSyms postSyms Sym)

open Tile.Construction.Select.SiteIndex (bits bits_cons bits_append)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

section Lengths

end Lengths

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem columnOrigin_coords (len c : ℕ) (hc : c < len) :
    Tile.Construction.Passes.Out.OutgoingSource.columnOrigin len c = ![32 * (c : ℤ), 0, 0] := by
  rw [← Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq 0 false,
    Tile.Construction.Take.Address.cbpStationOrigin_eq _ _ _ _ hc]

section CBP

variable {root : Root} (h : AnchoredRoot code hcode hseed root)
  (phase : Fin (root.content.n+1))

include h

end CBP

section FUP

variable {root : Root} (h : AnchoredRoot code hcode hseed root) (pass : Fin 9)

include h

end FUP

open Tile.Checker.FiniteSingletonTrace (PhysicalMove)

open Tile.Construction.Passes.Fan.Route (segmentPiece lowerCorners lowerPoints routeColumn point tailPoints tailPiece serialPiece headPoints)

section FAN

variable {root : Root} (h : AnchoredRoot code hcode hseed root)

include h

end FAN

end Tile.Construction.Dispatch.Cube



end

end

-- source: Tile.Construction.Select.SeamLifts
section

set_option autoImplicit false

namespace Tile.Construction.Select.SeamLifts

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef WordVersion NativeFrame)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

section Assembly

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- A birth-parent source witness, with its bindings, gives `EdgeData`.  No total ancestry. -/
theorem admit_birth (raw : RawSkeleton history)
    (c p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (prev : Prior history c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (s : AuthSource code hcode hseed)
    (node : s.move = ((history.placement c).position, (history.placement c).tile))
    (choice : s.ChoiceBound history c) (root : s.RootBound history c)
    (declared : s.DeclaredParent (.birth (history.rank p)))
    (edge : AuthSourceEdge (.birth (history.rank c)) (prev p hp).source s)
    (selected : ∀ d : DispatchOccurrence, s = .dispatch d →
      SelectedRootBindingPrior prev d.source.root) : Admitted raw c prev := by
  let reg : AuthRegistration history c := ⟨s, node, choice, root⟩
  refine ⟨reg, ?_, selected⟩
  refine ⟨?_, ?_, ?_⟩
  · change s.DeclaredParent (raw.parent c).atom.ref
    rw [hpar]
    exact declared
  · intro a ha
    rw [hpar] at ha
    cases ha
  · intro m hm
    have hpm : history.rank p = m := by
      rw [hpar] at hm
      exact EntryRef.birth.inj hm
    exact ⟨p, hp, hpm, edge⟩

/-- The corresponding fact for a new outgoing occurrence. -/
theorem outgoing_none_bound (d : OutOccurrence)
    (c : history.NonseedOccurrence)
    (href : d.ref = .birth (history.rank c)) (hnone : d.choice = none) :
    (AuthSource.outgoing d : AuthSource code hcode hseed).ChoiceBound history c := by
  refine ⟨href, ?_, ?_⟩
  · cases hs : d.source <;>
      simp [Tile.Construction.Passes.Out.OutgoingSource.Occurrence.ChoiceBinding, hs, hnone]
  · intro ref h
    rw [hnone] at h
    cases h

end Assembly

section RootOf

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}

end RootOf

section S2

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} (raw : RawSkeleton history) (n : ℕ)
  (T : Tower raw n)

end S2

section Context

variable {code : CanonicalTargetCode 2} (hcode : code.Valid)

end Context

section SeedShape

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

open Tile.Construction.Seed.MacroSeedWord (seedCB seedProbe)

end SeedShape

end

end Tile.Construction.Select.SeamLifts



end

-- source: Tile.Construction.Select.InteriorLift
section

set_option autoImplicit false

namespace Tile.Construction.Select.InteriorLift

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- Positive R5 contact is symmetric across the shared face. -/
theorem bond_flip (u v : TileType 3 (GluePort String)) (e : Direction 3)
    (h : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw u v e) :
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw v u
        e.opposite := by
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (u e) (v e.opposite) at h
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (v e.opposite)
      (u e.opposite.opposite)
  rw [Direction.opposite_opposite]
  obtain ⟨l, hu, hv, hs⟩ := (GluePhysics.bond_pos_iff _ _ _).mp h
  exact (GluePhysics.bond_pos_iff _ _ _).mpr ⟨l, hv, hu, hs⟩

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

section Birth

variable {raw : RawSkeleton history} {n : Nat} (T : Tower raw n)
  (c : history.NonseedOccurrence) (hc : history.rank c = n)
  (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
  (hpar : (raw.parent c).atom.ref = .birth (history.rank p))

include hpar in
/-- **The birth contact.** The child is the neighbour of its registered parent across the
reversed raw-parent face, a U* stock tile in positive contact with the parent's tile there, at
a cell outside the parent's blocked cells. -/
theorem birth_contact :
    (history.placement c).position =
        nbr (prevOf T c hc p hp).source.move.1 (raw.parent c).direction.opposite ∧
      (history.placement c).tile ∈
          Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock ∧
      0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
          (prevOf T c hc p hp).source.move.2
        (history.placement c).tile (raw.parent c).direction.opposite ∧
      (history.placement c).position ∉ (prevOf T c hc p hp).source.Blk := by
  have hnode := (prevOf T c hc p hp).node_eq
  obtain ⟨hpos, htile⟩ := Tile.Construction.Invariant.ParentPresent.parentOf_node raw hpar
  obtain ⟨past⟩ := history.finitePast_nonempty c
  have hatt := Tile.Construction.Invariant.ParentPresent.past_canAttach c past
  have hadj := (raw.parent c).adjacent
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hnode]
    change (history.placement c).position =
      nbr (history.placement p).position (raw.parent c).direction.opposite
    rw [← hpos, ← hadj]
    exact (nbr_nbr_opposite _ _).symm
  · have h := hatt.1
    rw [Tile.Construction.Platform.Construction.simulator_stock] at h
    exact h
  · rw [hnode]
    change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (history.placement p).tile
      (history.placement c).tile (raw.parent c).direction.opposite
    have h := (raw.parent c).positive
    rw [Tile.Construction.Platform.Construction.simulator_glue, htile] at h
    exact bond_flip _ _ _ h
  · intro hq
    have hocc := Tile.Construction.Tower.BlockedOccupied.blk_occupied T p c (hc ▸ hp) hp past _ hq
    exact hocc hatt.2.1

end Birth

section Receiver

variable {raw : RawSkeleton history} {n : Nat} (T : Tower raw n)
  (c : history.NonseedOccurrence) (hc : history.rank c = n)
  (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
  (hpar : (raw.parent c).atom.ref = .birth (history.rank p))

end Receiver

end

end Tile.Construction.Select.InteriorLift



end

-- source: Tile.Construction.Return.KeyedReturnContact
section

set_option autoImplicit false

namespace Tile.Construction.Return.KeyedReturnContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute (Port Key Role sourceFaces spell)

open Tile.Construction.Passes.Out.BtermLiftJ (RT tileOf refSys refStock bodyM routeM blockers luTile standTile inDir recvR)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame)

open Tile.Construction.Family.OwnedFrame (turnJ)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

theorem place_nbr (f : NativeFrame) (p : Position 3) (e : Direction 3) :
    nbr (f.place p) (turnJ f.turn e) = f.place (nbr p e) :=
  (Tile.Construction.Intake.DeliveryLinks.place_step f p e).symm

end Tile.Construction.Return.KeyedReturnContact



end

-- source: Tile.Construction.Arm.Parents
section

set_option autoImplicit false

namespace Tile.Construction.Arm.Parents

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace (PhysicalMove PhysicalTile)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove SourcePiece WordVersion Engine bitRun plainTile)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial Linked)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root CbpExit)

open Tile.Construction.Select.PrefixEffect (OutputPath)

noncomputable section

namespace Travel

open Tile.Construction.Passes.Lift.PaintChain

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Construction.Family.SelectKeyedRoute (Port tailStep)

open Tile.Construction.Passes.Lift.Lift1J (relabel relabelMove relabel_relabel)

/-- The original station begins with its literal reader LU. -/
theorem station_head (p : Tile.Construction.Travel.J.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) (b : Bool) :
    (Tile.Construction.Travel.TrvStation.stationPiece p s b).head?=
      some (pos (-1) 1 1,Tile.Construction.Travel.TrvReader.readerTile p s b .lu) := by
  simp only [Tile.Construction.Travel.TrvStation.stationPiece,
      Tile.Construction.Travel.TrvStation.nativeStationPiece,
    Tile.Construction.Travel.TrvReader.readerPiece, List.map_cons, List.cons_append,
        List.head?_cons,
    Tile.Construction.Travel.TrvReader.readerPos]

end Travel

namespace NegativeShear

open Tile.Checker.TreeStock (pos yp ym zp zm)

end NegativeShear

end

end Tile.Construction.Arm.Parents



end

-- source: Tile.Construction.Head.EvenOutRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Head.EvenOutRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select.Data (geomB readGuard exitGuard occList)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts (Admitted admit_birth)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame WordVersion OutColumn OutExit Occurrence SourcePiece EntryRef cbpData cbpStationOrigin SourceSuccessor SourceGraph PieceJoin)

open Tile.Construction.Labels.SelExhaustion (tab srcSys σk)

open Tile.Construction.Native.SelectClassifier (renderSelect)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock Tile.Construction.Family.Family.stock Data.stock Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory Tile.Construction.Passes.Delay.DepositRepairStock.E Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {n : Nat}

theorem successor_of_node (before after : Occurrence)
    (graph : Tile.Construction.Passes.Out.OutgoingSource.SourceGraph before after)
    (parent : after.parent = before.ref) (frame : after.frame = before.frame)
    (pred : after.predecessorLocal = before.localMove.1)
    (out : Direction 3) (adj : nbr before.localMove.1 out = after.localMove.1)
    (bond : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw before.tile after.tile
      (before.frame.direction out)) : SourceSuccessor before after := by
  have reverse : nbr after.localMove.1 out.opposite = before.localMove.1 := by
    rw [← adj]
    exact nbr_nbr_opposite _ _
  have input : after.inputFace = before.frame.direction out.opposite := by
    unfold Occurrence.inputFace
    rw [frame,pred,Tile.Construction.Orientation.SelectInput.routeDirection_eq_of_nbr _ _ _ reverse]
  have opp : before.frame.direction out.opposite = (before.frame.direction out).opposite :=
    QuarterTurn.rotateDirection_opposite _ out
  obtain ⟨l,hp,hc⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ bond
  refine ⟨graph,parent,?_,?_,l,?_,?_⟩
  · simp only [Occurrence.position,Occurrence.predecessorPosition,frame,pred]
  · rw [input,Occurrence.position,frame]
    change nbr (before.frame.place after.localMove.1)
      (Tile.Construction.Family.OwnedFrame.turnJ before.frame.turn out.opposite) = before.frame.place before.localMove.1
    rw [Tile.Construction.Return.KeyedReturnContact.place_nbr,reverse]
  · rw [input,opp]
    exact hc
  · rw [input,opp,Direction.opposite_opposite]
    exact hp

theorem serial_child (d : Occurrence) (ref : EntryRef)
    (next : d.index.val+1 < (d.source.moves d.frame.turn).length)
    (mono : d.source.choiceReached d.index.val = true → d.source.choiceReached (d.index.val+1) = true) :
    ∃ a : Occurrence, a.ref = ref ∧ a.parent = d.ref ∧ a.source = d.source ∧
      a.frame = d.frame ∧ a.index.val = d.index.val+1 ∧ Tile.Construction.Passes.Out.OutgoingSource.ChoiceStep d a := by
  let ch : Option EntryRef := match d.choice with
    | some old => some old
    | none => if d.source.choiceReached (d.index.val+1) then some ref else none
  have eq : ch.isSome = d.source.choiceReached (d.index.val+1) := by
    cases hc : d.choice with
    | none => simp only [ch,hc]; cases d.source.choiceReached (d.index.val+1) <;> rfl
    | some old =>
      have reached : d.source.choiceReached d.index.val = true := by
        simpa only [hc,Option.isSome_some] using d.choice_eq.symm
      simpa only [ch,hc,Option.isSome_some] using (mono reached).symm
  let a : Occurrence := {d with ref:=ref,parent:=d.ref,index:=⟨d.index.val+1,next⟩,choice:=ch,choice_eq:=eq}
  refine ⟨a,rfl,rfl,rfl,rfl,rfl,?_⟩
  unfold Tile.Construction.Passes.Out.OutgoingSource.ChoiceStep
  cases hc : d.choice with
  | some old => simp only [hc,a,ch]
  | none =>
    simp only [hc,a,ch]
    cases d.source.choiceReached (d.index.val+1) <;> simp

end

end Tile.Construction.Head.EvenOutRegistration



end

-- source: Tile.Construction.Passes.Lift.LftCopyReceiver
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.Colour

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver.Colour

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Passes.Lift.PaintLiftStock (copyRef)

theorem route_witness (en : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR)
    (hen : en ∈ actualE) :
    ∃ m ∈ Tile.Construction.Passes.Lift.Lift1RouteJ.routeR 2, m.2 = en.t := by
  have h2 : Tile.Construction.Passes.Lift.Lift1RouteJ.routeR 2 =
      Tile.Construction.Passes.Lift.Lift1RouteJ.TR.map
          (Tile.Construction.Passes.Lift.Lift1RouteJ.txR 32) ++
      ((Tile.Construction.Passes.Lift.Lift1RouteJ.LoR true ++
          Tile.Construction.Passes.Lift.Lift1RouteJ.WR).map
          (Tile.Construction.Passes.Lift.Lift1RouteJ.txR 32) ++
        (Tile.Construction.Passes.Lift.Lift1RouteJ.LoR false ++
            Tile.Construction.Passes.Lift.Lift1RouteJ.WR).map
            (Tile.Construction.Passes.Lift.Lift1RouteJ.txR 0)) ++
      Tile.Construction.Passes.Lift.Lift1RouteJ.HR := by
    simp only [Tile.Construction.Passes.Lift.Lift1RouteJ.routeR, List.range_succ, List.range_zero,
        List.nil_append,
      List.reverse_cons, List.reverse_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl
  simp only [actualE, List.mem_append] at hen
  rcases hen with (((h | h) | h) | h) | h
  · obtain ⟨m, hm, same⟩ := Tile.Construction.Passes.Lift.Lft1RouteOrient.annotateR_mem _ _ en h
    refine ⟨Tile.Construction.Passes.Lift.Lift1RouteJ.txR 32 m, ?_, same.symm⟩
    rw [h2]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hm))
  · obtain ⟨m, hm, same⟩ := Tile.Construction.Passes.Lift.Lft1RouteOrient.annotateR_mem _ _ en h
    refine ⟨Tile.Construction.Passes.Lift.Lift1RouteJ.txR 32 m, ?_, same.symm⟩
    rw [h2]
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_left _ hm))))
  · obtain ⟨m, hm, same⟩ := Tile.Construction.Passes.Lift.Lft1RouteOrient.annotateR_mem _ _ en h
    refine ⟨Tile.Construction.Passes.Lift.Lift1RouteJ.txR 0 m, ?_, same.symm⟩
    rw [h2]
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_map_of_mem (List.mem_append_left _ hm))))
  · obtain ⟨m, hm, same⟩ := Tile.Construction.Passes.Lift.Lft1RouteOrient.annotateR_mem _ _ en h
    refine ⟨Tile.Construction.Passes.Lift.Lift1RouteJ.txR 32 m, ?_, same.symm⟩
    rw [h2]
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_right _ hm))))
  · obtain ⟨m, hm, same⟩ := Tile.Construction.Passes.Lift.Lft1RouteOrient.annotateR_mem _ _ en h
    exact ⟨m, by rw [h2]; exact List.mem_append_right _ hm, same.symm⟩

/-- Source decomposition of the actual emitted route, without the prospective
one-face LU included in allE for checking outputs. -/
theorem routeR_actual (n : Nat) (m : Tile.Construction.Passes.Lift.Lift1RouteJ.MoveR)
    (hm : m ∈ Tile.Construction.Passes.Lift.Lift1RouteJ.routeR n) :
    ∃ en ∈ actualE, en.t = m.2 := by
  have sT : ∀ en ∈ Tile.Construction.Passes.Lift.Lift1RouteJ.eT, en ∈ actualE := by
    intros; simp only [actualE, List.mem_append]; tauto
  have sLt : ∀ en ∈ Tile.Construction.Passes.Lift.Lift1RouteJ.eLo true, en ∈ actualE := by
    intros; simp only [actualE, List.mem_append]; tauto
  have sLf : ∀ en ∈ Tile.Construction.Passes.Lift.Lift1RouteJ.eLo false, en ∈ actualE := by
    intros; simp only [actualE, List.mem_append]; tauto
  have sW : ∀ en ∈ Tile.Construction.Passes.Lift.Lift1RouteJ.eW, en ∈ actualE := by
    intros; simp only [actualE, List.mem_append]; tauto
  have sH : ∀ en ∈ Tile.Construction.Passes.Lift.Lift1RouteJ.eH, en ∈ actualE := by
    intros; simp only [actualE, List.mem_append]; tauto
  simp only [Tile.Construction.Passes.Lift.Lift1RouteJ.routeR, List.mem_append, List.mem_map,
      List.mem_flatMap] at hm
  rcases hm with (⟨m0, hm0, rfl⟩ | ⟨i, -, m0, hm0, rfl⟩) | hm
  · obtain ⟨en, hen, he⟩ := Tile.Construction.Passes.Lift.Lft1RouteOrient.annotateR_tiles _ _ m0 hm0
    exact ⟨en, sT en hen, he⟩
  · rw [Tile.Construction.Passes.Lift.Lft1RouteOrient.txR_snd]
    rcases hm0 with hm0 | hm0
    · cases hf : decide (i + 1 = n)
      · rw [hf] at hm0
        obtain ⟨en, hen, he⟩ := Tile.Construction.Passes.Lift.Lft1RouteOrient.annotateR_tiles _ _ m0
            hm0
        exact ⟨en, sLf en hen, he⟩
      · rw [hf] at hm0
        obtain ⟨en, hen, he⟩ := Tile.Construction.Passes.Lift.Lft1RouteOrient.annotateR_tiles _ _ m0
            hm0
        exact ⟨en, sLt en hen, he⟩
    · obtain ⟨en, hen, he⟩ := Tile.Construction.Passes.Lift.Lft1RouteOrient.annotateR_tiles _ _ m0
        hm0
      exact ⟨en, sW en hen, he⟩
  · obtain ⟨en, hen, he⟩ := Tile.Construction.Passes.Lift.Lft1RouteOrient.annotateR_tiles _ _ m hm
    exact ⟨en, sH en hen, he⟩

end Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.NativeReflection

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Family.FOrientCore (OrientedBy)

open Tile.Construction.Travel.TrvStationOrient (rot)

open Tile.Construction.Passes.Lift.LftCopyGrammar (RecvLft)

end Tile.Construction.Passes.Lift.LftCopyReceiver.NativeReflection

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

attribute [local irreducible] Tile.Construction.Passes.Lift.Lft1Control.sourceStateName
  Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName
      Tile.Construction.Passes.Lift.Lft1Spelling.transitionTuple

end Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMarks

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

open Tile.Construction.Passes.Lift.LftCopyGrammar

end Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMarks

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.DlyMarks

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver.DlyMarks

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

open Tile.Construction.Family.FOrientCore (OrientedBy)

open Tile.Construction.Travel.TrvStationOrient (rot)

open Tile.Construction.Passes.Lift.LftCopyGrammar (RecvLft)

end Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.SourceNamespace

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

attribute [local irreducible] Tile.Construction.Passes.Lift.Lft1Control.sourceStateName

end Tile.Construction.Passes.Lift.LftCopyReceiver.SourceNamespace

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.StructuralForeign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Family.OwnedCore

namespace Z10Source

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

end Z10Source

end Tile.Construction.Passes.Lift.LftCopyReceiver.StructuralForeign

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

open Tile.Construction.Travel.TrvStationOrient (rot)

open Tile.Construction.Family.OwnedCore

end Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Travel.TrvStationOrient (rot)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

end Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.SourceGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Passes.Lift.Lift1RouteJ

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P blk GoodRoute nbr_P mem_dirs)

open SourceMembership (actualE)

variable {L' : Type} [DecidableEq L']

attribute [local irreducible] eT eLo eW eH luE TR LoR WR HR

end Tile.Construction.Passes.Lift.LftCopyReceiver.SourceGeometry

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.Terminal

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

/-- The last original COPY pass answers its actual TRAVEL launch with the
complete first reader. The query carries the COPY source's outer frame;
there is no intrinsic DELAY gate rotation at this handoff. -/
theorem copy1_launch_fibre (f : Fin 4) (p : Parity) (mu : Mode) :
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre zm
      (some
          (Tile.Construction.Frames.Frozen.label f
          (Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p 1 mu))) =
      {Tile.Construction.Passes.Delay.DepositTravelBoundary.renderedLU f (if mu then .T else .D)
          p.flip} := by
  have launch : Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p 1 mu =
      Tile.Construction.Family.F0DelayTagged.gateBase (if mu then .T else .D) p.flip := by
    change Tile.Construction.Travel.TrvRoute.trvLaunch p.flip (if mu then .T else .D) = _
    cases mu
    · exact Tile.Construction.Passes.Delay.DepositTravelBoundary.initial_lo3 .D p.flip
    · exact Tile.Construction.Passes.Delay.DepositTravelBoundary.initial_lo3 .T p.flip
  rw [launch, Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame,
    ← Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame]
  exact Tile.Construction.Passes.Delay.DepositRepairFibres.travel_gate_fibre f
      (if mu then .T else .D) p.flip

end Tile.Construction.Passes.Lift.LftCopyReceiver.Terminal



end

-- source: Tile.Construction.Passes.Tdm.RouteRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.RouteRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (yp ym)

open Tile.Construction.Passes.Tdm.Core (Pass Mode)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdm.RouteRef (spellTM)

open Tile.Construction.Passes.Tdm.SpellInj (phi castP modeStr)

open Tile.Construction.Passes.Lift.SpellFaithful (NotShear Shallow)

namespace ActualInput

open Tile.Construction.Passes.Lift.Lift1RouteJ (MoveR setFaceR)

open Tile.Construction.Passes.Tdn.RouteJ (shiftedT crossedGlueT bridgeTileT bridgeMovesT beforeBridgeT afterBridgeT shearGoT shearMovesT)

open Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain (GoodLabel TileGood YNoLaunch AllGood RawGood)

end ActualInput

open Tile.Construction.Passes.Out.OutgoingSource

/-- Extract the actual next step of an existing checked route at any
ordinal. This is structural list recursion, with no length enumeration. -/
theorem good_at {L : Type} [DecidableEq L] (S : Tile.ATAM.System 3 L)
    (B : Finset (Position 3)) (pred : Position 3) (xs : List (PhysicalMove 3 L))
    (good : Tile.Construction.Passes.Out.BtermLiftJ.GoodRoute S B pred xs)
    (i : Nat) (a b : PhysicalMove 3 L)
    (current : xs[i]?=some a) (next : xs[i+1]?=some b) :
    Tile.Construction.Passes.Out.BtermLiftJ.GoodStep S B (previous pred xs i) a b := by
  induction xs generalizing pred i with
  | nil => simp at current
  | cons first rest ih =>
    cases rest with
    | nil =>
      have bound := (List.getElem?_eq_some_iff.mp next).1
      simp only [List.length_cons,List.length_nil] at bound
      omega
    | cons second rest =>
      change Tile.Construction.Passes.Out.BtermLiftJ.GoodStep S B pred first second ∧
        Tile.Construction.Passes.Out.BtermLiftJ.GoodRoute S B first.1 (second::rest) at good
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at current
        simp only [Nat.zero_add,List.getElem?_cons_succ,List.getElem?_cons_zero,
          Option.some.injEq] at next
        subst a; subst b
        exact good.1
      | succ i =>
        have same : previous pred (first::second::rest) (i+1)=
            previous first.1 (second::rest) i := by
          cases i with
          | zero => rfl
          | succ k =>
            have bound : k < (second::rest).length := by
              have h := (List.getElem?_eq_some_iff.mp current).1
              simp only [List.length_cons] at h ⊢
              omega
            simp only [previous,List.getElem?_cons_succ,List.getElem?_eq_getElem bound,
              Option.map_some,Option.getD_some]
        rw [same]
        exact ih first.1 good.2 i current next

open Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

attribute [local irreducible] SourcePiece.moves

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

end Tile.Construction.Passes.Tdm.RouteRegistration

namespace Tile.Construction.Passes.Tdm.RouteRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.Lift1J (Pt)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR serialTileR tailForkTileR westTileR middleForkTileR setFaceR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR eT eLo eW eH allE inLabR roleTileL roleTileU baseTileL bridgeRoleL crossedL tailTileL lowerTileL headTileL clearAndSetL tile2R)

open Tile.Construction.Passes.Tdm.RouteFamily (Role)

open Tile.Construction.Passes.Tdm.RouteShear (ShearedRole Crossing)

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion SourcePiece StringMove Occurrence plainTile plainTile_eq)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

end Tile.Construction.Passes.Tdm.RouteRegistration

namespace Tile.Construction.Passes.Tdm.RouteRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR inLabR)

open Tile.Construction.Passes.Tdm.RouteRef (spellTM rTileM)

open Tile.Construction.Passes.Lift.SpellFaithful (NotShear Shallow)

open Tile.Construction.Family.OwnedCore (StemIn HeadIn Sep)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

end Tile.Construction.Passes.Tdm.RouteRegistration

namespace Tile.Construction.Passes.Tdm.RouteRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (Ent inLab)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.StructJ (tag entsN)

open Tile.Construction.Passes.Tdn.RouteJ (EntR inLabR)

open Tile.Construction.Passes.Tdm.RouteRef (spellTM rTileM)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

end Tile.Construction.Passes.Tdm.RouteRegistration

namespace Tile.Construction.Passes.Tdm.RouteRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR inLabR)

open Tile.Construction.Passes.Tdm.RouteRef (spellTM)

open Tile.Construction.Passes.Lift.SpellFaithful (NotShear Shallow)

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

end Tile.Construction.Passes.Tdm.RouteRegistration

namespace Tile.Construction.Passes.Tdm.RouteRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR inLabR)

open Tile.Construction.Passes.Tdm.RouteRef (spellTM rTileM)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

end Tile.Construction.Passes.Tdm.RouteRegistration

namespace Tile.Construction.Passes.Tdm.RouteRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Tdm.Core (Pass)

open Tile.Construction.Passes.Out.OutgoingSource Tile.Construction.Tower.History

open Tile.Construction.Prefix.Source Tile.Construction.Tower.BirthChain

open Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Select.SeamLifts

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end Tile.Construction.Passes.Tdm.RouteRegistration



end

-- source: Tile.Construction.Passes.Lift.LftCopyRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.LftCopyRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Tower.PredCell

open Tile.Construction.Select.SeamLifts (Admitted admit_birth)

end Tile.Construction.Passes.Lift.LftCopyRegistration

namespace Tile.Construction.Passes.Lift.LftCopyRegistration.Coordinates

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Tower.PredCell

open Tile.Construction.Select.SeamLifts (Admitted admit_birth)

open Tile.Construction.Travel.TrvStationOrient (rot)

theorem pull_injective (turn : Fin 4) : Function.Injective (pull turn) := by
  intro a b equal
  funext d
  have h:=congrFun equal ((Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow turn.val)).symm d)
  simpa only [pull,rot,Equiv.apply_symm_apply] using h

theorem opposite (turn : Fin 4) (d : Direction 3) :
    rot turn d.opposite=(rot turn d).opposite :=
  QuarterTurn.rotateDirection_opposite _ d

theorem incoming (S : System 3 String) (turn : Fin 4)
    (anchor : PhysicalTile 3 String) (member : anchor ∈ S.tileSet)
    (a u : PhysicalTile 3 String) (d : Direction 3) :
    pull turn u ∈ incomingTiles (system S turn anchor member) (pull turn a) d ↔
      u ∈ incomingTiles S a (rot turn d) := by
  simp only [mem_incomingTiles,system,Tile.Construction.Travel.TdnJ.oneTileSystem,Finset.mem_image]
  constructor
  · rintro ⟨⟨v,hv,equal⟩,positive⟩
    have same:=pull_injective turn equal
    subst v
    refine ⟨hv,?_⟩
    simpa only [pull,opposite] using positive
  · rintro ⟨hu,positive⟩
    refine ⟨⟨u,hu,rfl⟩,?_⟩
    simpa only [pull,opposite] using positive

theorem singleton (S : System 3 String) (turn : Fin 4)
    (anchor : PhysicalTile 3 String) (member : anchor ∈ S.tileSet)
    (a b : PhysicalTile 3 String) (d : Direction 3) :
    incomingTiles (system S turn anchor member) (pull turn a) d={pull turn b} ↔
      incomingTiles S a (rot turn d)={b} := by
  constructor
  · intro native
    ext u
    constructor
    · intro hu
      have h:=(incoming S turn anchor member a u d).mpr hu
      rw [native,Finset.mem_singleton] at h
      exact Finset.mem_singleton.mpr (pull_injective turn h)
    · intro hu
      have same:=Finset.mem_singleton.mp hu
      subst u
      apply (incoming S turn anchor member a b d).mp
      rw [native]
      exact Finset.mem_singleton_self _
  · intro world
    ext v
    constructor
    · intro hv
      obtain ⟨stock,_⟩ := mem_incomingTiles.mp hv
      change v ∈ S.tileSet.image (pull turn) at stock
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp stock
      have h:=(incoming S turn anchor member a u d).mp hv
      rw [world,Finset.mem_singleton] at h
      subst u
      exact Finset.mem_singleton_self _
    · intro hv
      rw [Finset.mem_singleton] at hv
      subst v
      apply (incoming S turn anchor member a b d).mpr
      rw [world]
      exact Finset.mem_singleton_self _

theorem empty (S : System 3 String) (turn : Fin 4)
    (anchor : PhysicalTile 3 String) (member : anchor ∈ S.tileSet)
    (a : PhysicalTile 3 String) (d : Direction 3) :
    incomingTiles (system S turn anchor member) (pull turn a) d=∅ ↔
      incomingTiles S a (rot turn d)=∅ := by
  constructor
  · intro native
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    have h:=(incoming S turn anchor member a u d).mpr hu
    rw [native] at h
    exact (Finset.notMem_empty _ h)
  · intro world
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨stock,_⟩ := mem_incomingTiles.mp hv
    change v ∈ S.tileSet.image (pull turn) at stock
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp stock
    have h:=(incoming S turn anchor member a u d).mp hv
    rw [world] at h
    exact (Finset.notMem_empty _ h)

/-- Transfer a native step back to the original system. The inventory is
not assumed rotation closed; the same full candidate is pulled both ways. -/
theorem step_to_world (S : System 3 String) (frame : NativeFrame)
    (anchor : PhysicalTile 3 String) (member : anchor ∈ S.tileSet)
    (B : Finset (Position 3)) (pred : Position 3) (a b : StringMove)
    (step : Tile.Construction.Passes.Out.BtermLiftJ.GoodStep (system S frame.turn anchor member) B
        pred
      (a.1,pull frame.turn a.2) (b.1,pull frame.turn b.2)) :
    Tile.Construction.Passes.Out.BtermLiftJ.GoodStep S (B.image frame.place) (frame.place pred)
      (frame.place a.1,a.2) (frame.place b.1,b.2) := by
  obtain ⟨out,edge,receivers,other⟩ := step
  refine ⟨rot frame.turn out,?_,(singleton S frame.turn anchor member a.2 b.2 out).mp receivers,?_⟩
  · change nbr (frame.place a.1) (Tile.Construction.Family.OwnedFrame.turnJ frame.turn
      out)=frame.place b.1
    rw [Tile.Construction.Return.KeyedReturnContact.place_nbr,edge]
  · intro e different
    let d:=(Tile.Construction.Family.FrameAction.dirPerm
        (Tile.Construction.Native.QT.rhoPow frame.turn.val)).symm e
    have direction : rot frame.turn d=e:=Equiv.apply_symm_apply _ e
    have notOut : d≠out:=by intro h; apply different; rw [←direction,h]
    rcases other d notOut with prior | blocked | blank
    · left
      rw [←direction]
      change nbr (frame.place a.1) (Tile.Construction.Family.OwnedFrame.turnJ frame.turn d)=_
      rw [Tile.Construction.Return.KeyedReturnContact.place_nbr,prior]
    · right;left
      rw [←direction]
      change nbr (frame.place a.1) (Tile.Construction.Family.OwnedFrame.turnJ frame.turn d) ∈ _
      rw [Tile.Construction.Return.KeyedReturnContact.place_nbr]
      exact Finset.mem_image.mpr ⟨_,blocked,rfl⟩
    · right;right
      rw [←direction]
      exact (empty S frame.turn anchor member a.2 d).mp blank

end Tile.Construction.Passes.Lift.LftCopyRegistration.Coordinates

namespace Tile.Construction.Passes.Lift.LftCopyRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Tower.PredCell

open Tile.Construction.Select.SeamLifts (Admitted admit_birth)

end Tile.Construction.Passes.Lift.LftCopyRegistration

namespace Tile.Construction.Passes.Lift.LftCopyRegistration.StationGeometry

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Tower.PredCell

open Tile.Construction.Select.SeamLifts (Admitted admit_birth)

open Tile.Construction.Passes.Lift.Lift1J (Parity Ent ents tag spellG spellG2 inLab relabel)

open Tile.Construction.Passes.Lift.Lft1Control (State)

open Tile.Construction.Travel.TrvStationOrient (rot)

/-- A whole-stock singleton query is transported into the literal native
coordinate image. The original candidate and the original glue are fixed. -/
theorem receiver (S : System 3 String)
    (stock : S.tileSet=Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (glue : S.glue=Tile.Construction.Platform.TileNumbering.glue) (turn : Fin 4)
    (anchor : PhysicalTile 3 String) (member : anchor ∈ S.tileSet)
    (a b : PhysicalTile 3 String) (d : Direction 3) (label : String)
    (face : a d=some label)
    (fibre : Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
        (rot turn d.opposite)
      (some (Tile.Construction.Frames.Frozen.label turn label))={plainTile turn b}) :
    incomingTiles (Coordinates.system S turn anchor member)
      (Coordinates.pull turn (plainTile turn a)) d =
      {Coordinates.pull turn (plainTile turn b)} := by
  apply (Coordinates.singleton S turn anchor member _ _ d).mpr
  have rendered : plainTile turn a (rot turn d)=some
      (Tile.Construction.Frames.Frozen.label turn label) := by
    rw [plainTile_eq,Tile.Construction.Frames.Frozen.tile_apply]
    simp only [rot,Equiv.symm_apply_apply,face,Option.map_some]
  rw [Tile.Construction.Family.Inventory.incomingTiles_eq_fibre
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory S stock
    (fun label => by rw [glue]; exact Nat.zero_lt_succ 0) _ _ _ rendered,
    ← Coordinates.opposite]
  exact fibre

theorem blank (S : System 3 String) (turn : Fin 4)
    (anchor : PhysicalTile 3 String) (member : anchor ∈ S.tileSet)
    (a : PhysicalTile 3 String) (d : Direction 3) (face : a d=none) :
    incomingTiles (Coordinates.system S turn anchor member)
      (Coordinates.pull turn (plainTile turn a)) d = ∅ := by
  apply (Coordinates.empty S turn anchor member _ d).mpr
  apply Tile.Construction.Family.Inventory.incomingTiles_eq_empty
  rw [plainTile_eq,Tile.Construction.Frames.Frozen.tile_apply]
  simp only [rot,Equiv.symm_apply_apply,face,Option.map_none]

theorem copy_next (S : System 3 String)
    (stock : S.tileSet=Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (glue : S.glue=Tile.Construction.Platform.TileNumbering.glue) (turn : Fin 4)
    (anchor : PhysicalTile 3 String) (member : anchor ∈ S.tileSet)
    (p : Parity) (pass : Fin 2) (mode bit : Bool) (a b : Ent)
    (next : b ∈ ents p bit bit) (face : a.t b.ind.opposite=some (inLab b)) :
    incomingTiles (Coordinates.system S turn anchor member)
      (Coordinates.pull turn (plainTile turn
        (Tile.Construction.Passes.Lift.LftCopyGrammar.copyStationTile p pass mode bit a)))
            b.ind.opposite =
      {Coordinates.pull turn (plainTile turn
        (Tile.Construction.Passes.Lift.LftCopyGrammar.copyStationTile p pass mode bit b))} := by
  apply receiver S stock glue turn anchor member _ _ _
    (spellG2 pass mode (tag p Tile.Construction.Passes.Lift.CopyFamily.identityState bit (inLab b)))
  · simp only [Tile.Construction.Passes.Lift.LftCopyGrammar.copyStationTile,relabel,face,
      Option.map_some]
  · simpa only [Direction.opposite_opposite,plainTile_eq] using
      Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily.star_copy_station p pass mode bit b
          next turn

theorem copy_good (S : System 3 String)
    (stock : S.tileSet=Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (glue : S.glue=Tile.Construction.Platform.TileNumbering.glue) (turn : Fin 4)
    (anchor : PhysicalTile 3 String) (member : anchor ∈ S.tileSet)
    (p : Parity) (pass : Fin 2) (mode bit final : Bool) (exit : PhysicalTile 3 String)
    (exitReceiver : ∀ en ∈ ents p bit bit,
      Tile.Construction.Passes.Lift.Lift1J.exitDir final≠en.ind →
      en.t (Tile.Construction.Passes.Lift.Lift1J.exitDir final)=some
          (Tile.Construction.Passes.Lift.Lift1J.exitLab final) →
      incomingTiles (Coordinates.system S turn anchor member)
        (Coordinates.pull turn
            (plainTile turn (Tile.Construction.Passes.Lift.LftCopyGrammar.copyStationTile p pass
            mode bit en)))
        (Tile.Construction.Passes.Lift.Lift1J.exitDir final) =
            {Coordinates.pull turn (plainTile turn exit)}) :
    Tile.Construction.Passes.Out.BtermLiftJ.GoodRoute (Coordinates.system S turn anchor member)
      (Tile.Construction.Passes.Lift.Lift1J.guardSet bit final)
          (Tile.Construction.Passes.Out.BtermLiftJ.P Tile.Construction.Passes.Lift.Lift1J.parentC)
      ((ents p bit bit).map
        (fun en => (Tile.Construction.Passes.Out.BtermLiftJ.P en.c,
          Coordinates.pull turn
              (plainTile turn (Tile.Construction.Passes.Lift.LftCopyGrammar.copyStationTile p pass
              mode bit en)))) ++
      [(Tile.Construction.Passes.Out.BtermLiftJ.P (Tile.Construction.Passes.Lift.Lift1J.exitCell
          final),Coordinates.pull turn (plainTile turn exit))]) := by
  apply Tile.Construction.Passes.Lift.Lift1J.good_of_ck (p:=p) (b:=bit) (final:=final)
  · intro a ha b hb different face
    exact copy_next S stock glue turn anchor member p pass mode bit a b hb face
  · intro a ha d different face
    apply blank S turn anchor member
    simp only [Tile.Construction.Passes.Lift.LftCopyGrammar.copyStationTile,relabel,face,
        Option.map_none]
  · exact exitReceiver
  · intro x hx;exact hx
  · exact (Tile.Construction.Passes.Lift.Lift1J.allShapes p bit bit).ck final

end Tile.Construction.Passes.Lift.LftCopyRegistration.StationGeometry

namespace Tile.Construction.Passes.Lift.LftCopyRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Tower.PredCell

open Tile.Construction.Select.SeamLifts (Admitted admit_birth)

/-- The original annotation records the actual preceding cell; its first
input direction follows from that cell and the checked first coordinate. -/
theorem annotated_head (pred : Tile.Construction.Passes.Out.BtermLiftJ.Pt)
    (moves : List Tile.Construction.Passes.Lift.Lift1J.MoveL)
        (en : Tile.Construction.Passes.Lift.Lift1J.Ent)
    (head : (Tile.Construction.Passes.Lift.Lift1J.annotate pred moves).head?=some en) :
    en.ind=Tile.Construction.Passes.Lift.Lift1J.dirTo en.c pred := by
  cases moves with
  | nil => cases head
  | cons m rest =>
    simp only [Tile.Construction.Passes.Lift.Lift1J.annotate,List.head?_cons,Option.some.injEq]
        at head
    subst en
    rfl

theorem station_head_input (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (b w : Bool)
    (en : Tile.Construction.Passes.Lift.Lift1J.Ent) (head :
        (Tile.Construction.Passes.Lift.Lift1J.ents p b w).head?=some en)
    (cell : en.c=(-1,1,1)) : en.ind=Tile.Checker.TreeStock.zm := by
  have h:=annotated_head Tile.Construction.Passes.Lift.Lift1J.parentC
      (Tile.Construction.Passes.Lift.Lift1J.stationL p b w) en head
  rw [cell] at h
  exact h.trans (by decide)

theorem copy_lu_fibre (turn : Fin 4) (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
    (pass : Fin 2) (mode : Bool) :
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
      (Tile.Construction.Travel.TrvStationOrient.rot turn Tile.Checker.TreeStock.zm)
      (some
          (Tile.Construction.Frames.Frozen.label turn
          (Tile.Construction.Passes.Lift.CopyFamily.copySpell pass mode
        (Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell
            (.lo p Tile.Construction.Passes.Lift.CopyFamily.identityState 3))))) =
      {plainTile turn (Tile.Construction.Passes.Lift.PaintLiftPass.copyLU p pass mode)} := by
  obtain ⟨en,head,cell,tile⟩ := (Tile.Construction.Passes.Lift.Lift1J.allShapes p false false).head
  have direction:=station_head_input p false false en head cell
  have label : Tile.Construction.Passes.Lift.Lift1J.spellG2 pass mode
      (Tile.Construction.Passes.Lift.Lift1J.tag p
          Tile.Construction.Passes.Lift.CopyFamily.identityState false
          (Tile.Construction.Passes.Lift.Lift1J.inLab en))=
      Tile.Construction.Passes.Lift.CopyFamily.copySpell pass mode
        (Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell
            (.lo p Tile.Construction.Passes.Lift.CopyFamily.identityState 3)) := by
    rw [Tile.Construction.Passes.Lift.Lift1J.inLab,tile,direction]
    rfl
  have full : Tile.Construction.Passes.Lift.LftCopyGrammar.copyStationTile p pass mode false en=
      Tile.Construction.Passes.Lift.PaintLiftPass.copyLU p pass mode := by
    rw [Tile.Construction.Passes.Lift.LftCopyGrammar.copyStationTile,tile]
    rfl
  have h:=Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily.star_copy_station p pass mode
      false en
    (List.mem_of_mem_head? head) turn
  rw [direction,label,full,←plainTile_eq] at h
  exact h

theorem copy_nonfinal_good (S : System 3 String)
    (stock : S.tileSet=Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (glue : S.glue=Tile.Construction.Platform.TileNumbering.glue) (turn : Fin 4)
    (anchor : PhysicalTile 3 String) (member : anchor ∈ S.tileSet)
    (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (pass : Fin 2) (mode bit : Bool) :
    Tile.Construction.Passes.Out.BtermLiftJ.GoodRoute (Coordinates.system S turn anchor member)
      (Tile.Construction.Passes.Lift.Lift1J.guardSet bit false)
          (Tile.Construction.Passes.Out.BtermLiftJ.P Tile.Construction.Passes.Lift.Lift1J.parentC)
      ((Tile.Construction.Passes.Lift.Lift1J.ents p bit bit).map
        (fun en => (Tile.Construction.Passes.Out.BtermLiftJ.P en.c,
          Coordinates.pull turn (plainTile turn
            (Tile.Construction.Passes.Lift.LftCopyGrammar.copyStationTile p pass mode bit en)))) ++
      [(Tile.Construction.Passes.Out.BtermLiftJ.P (31,1,1),Coordinates.pull turn
        (plainTile turn (Tile.Construction.Passes.Lift.PaintLiftPass.copyLU p pass mode)))]) := by
  apply StationGeometry.copy_good S stock glue turn anchor member p pass mode bit false
  intro en hen different face
  apply StationGeometry.receiver S stock glue turn anchor member _ _ _
    (Tile.Construction.Passes.Lift.CopyFamily.copySpell pass mode
      (Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell
          (.lo p Tile.Construction.Passes.Lift.CopyFamily.identityState 3)))
  · change en.t Tile.Checker.TreeStock.zp=some (.lo true 3) at face
    simp only [Tile.Construction.Passes.Lift.LftCopyGrammar.copyStationTile,
        Tile.Construction.Passes.Lift.Lift1J.relabel,Tile.Construction.Passes.Lift.Lift1J.exitDir,
      Bool.false_eq_true,if_false,if_true,face,Option.map_some]
    change some (Tile.Construction.Passes.Lift.Lift1J.spellG2 pass mode
      (Tile.Construction.Passes.Lift.Lift1J.tag p
          Tile.Construction.Passes.Lift.CopyFamily.identityState bit (.lo true 3)))=_
    simp only [Tile.Construction.Passes.Lift.Lift1J.tag,Tile.Construction.Passes.Lift.Lift1J.tag',
        Tile.Construction.Passes.Lift.CopyFamily.identity_step]
    rfl
  · exact copy_lu_fibre turn p pass mode

theorem tail_head_member :
    Tile.Construction.Passes.Lift.Lift1RouteJ.headE Tile.Construction.Passes.Lift.Lift1RouteJ.eT ∈
        Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.actualE := by
  have first : Tile.Construction.Passes.Lift.Lift1RouteJ.headE
              Tile.Construction.Passes.Lift.Lift1RouteJ.eT ∈
              Tile.Construction.Passes.Lift.Lift1RouteJ.eT := by
    cases shape : Tile.Construction.Passes.Lift.Lift1RouteJ.eT with
    | nil => exact (Tile.Construction.Passes.Lift.Lift1RouteJ.eT_ne shape).elim
    | cons a rest => simp only [Tile.Construction.Passes.Lift.Lift1RouteJ.headE,shape,
        List.headD_cons,List.mem_cons_self]
  simp only [Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.actualE,List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl first)))

theorem tail_head_data :
    (Tile.Construction.Passes.Lift.Lift1RouteJ.headE
        Tile.Construction.Passes.Lift.Lift1RouteJ.eT).ind=Tile.Checker.TreeStock.ym ∧
      Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR
          (Tile.Construction.Passes.Lift.Lift1RouteJ.headE
          Tile.Construction.Passes.Lift.Lift1RouteJ.eT)=.resetStart := by
  constructor <;> rfl

theorem copy_tail_fibre (turn : Fin 4) (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
    (pass : Fin 2) (mode : Bool) :
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
      (Tile.Construction.Travel.TrvStationOrient.rot turn Tile.Checker.TreeStock.ym)
      (some (Tile.Construction.Frames.Frozen.label turn
        (Tile.Construction.Passes.Lift.CopyFamily.copySpell pass mode
            (Tile.Construction.Passes.Lift.Lft1Route.resetStart p .D)))) =
      {plainTile turn (Tile.Construction.Passes.Lift.LftCopyGrammar.copyRouteTile p pass mode
        (Tile.Construction.Passes.Lift.Lift1RouteJ.headE
            Tile.Construction.Passes.Lift.Lift1RouteJ.eT))} := by
  have h:=Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily.star_copy_route p pass mode _
      tail_head_member turn
  rw [tail_head_data.1,tail_head_data.2,←plainTile_eq] at h
  exact h

theorem copy_final_good (S : System 3 String)
    (stock : S.tileSet=Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (glue : S.glue=Tile.Construction.Platform.TileNumbering.glue) (turn : Fin 4)
    (anchor : PhysicalTile 3 String) (member : anchor ∈ S.tileSet)
    (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (pass : Fin 2) (mode bit : Bool) :
    Tile.Construction.Passes.Out.BtermLiftJ.GoodRoute (Coordinates.system S turn anchor member)
      (Tile.Construction.Passes.Lift.Lift1J.guardSet bit true)
          (Tile.Construction.Passes.Out.BtermLiftJ.P Tile.Construction.Passes.Lift.Lift1J.parentC)
      ((Tile.Construction.Passes.Lift.Lift1J.ents p bit bit).map
        (fun en => (Tile.Construction.Passes.Out.BtermLiftJ.P en.c,
          Coordinates.pull turn (plainTile turn
            (Tile.Construction.Passes.Lift.LftCopyGrammar.copyStationTile p pass mode bit en)))) ++
      [(Tile.Construction.Passes.Out.BtermLiftJ.P (31,2,0),Coordinates.pull turn
        (plainTile turn (Tile.Construction.Passes.Lift.LftCopyGrammar.copyRouteTile p pass mode
          (Tile.Construction.Passes.Lift.Lift1RouteJ.headE
              Tile.Construction.Passes.Lift.Lift1RouteJ.eT))))]) := by
  apply StationGeometry.copy_good S stock glue turn anchor member p pass mode bit true
  intro en hen different face
  apply StationGeometry.receiver S stock glue turn anchor member _ _ _
    (Tile.Construction.Passes.Lift.CopyFamily.copySpell pass mode
        (Tile.Construction.Passes.Lift.Lft1Route.resetStart p .D))
  · change en.t Tile.Checker.TreeStock.yp=some .reset at face
    simp only [Tile.Construction.Passes.Lift.LftCopyGrammar.copyStationTile,
        Tile.Construction.Passes.Lift.Lift1J.relabel,Tile.Construction.Passes.Lift.Lift1J.exitDir,
      Bool.false_eq_true,if_false,if_true,face,Option.map_some]
    change some (Tile.Construction.Passes.Lift.CopyFamily.copySpell pass mode
      (Tile.Construction.Passes.Lift.Lift1J.spellG (.rdr p
          (Tile.Construction.Passes.Lift.Lft1Control.step
          Tile.Construction.Passes.Lift.CopyFamily.identityState bit) .reset)))=_
    rw [Tile.Construction.Passes.Lift.CopyFamily.identity_step,
      Tile.Construction.Passes.Lift.Lift1J.final_reset_spell p _ .D
          Tile.Construction.Passes.Lift.PaintLiftCopy.identity_key]
  · exact copy_tail_fibre turn p pass mode

end Tile.Construction.Passes.Lift.LftCopyRegistration

namespace Tile.Construction.Passes.Lift.LftCopyRegistration.RouteGeometry

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Tower.PredCell

open Tile.Construction.Select.SeamLifts (Admitted admit_birth)

open Tile.Construction.Passes.Lift.Lift1RouteJ

open Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership (actualE)

theorem all_entries (en : EntR) (member : en ∈ allE) :
    en ∈ actualE ∨ en=luE := by
  have split : allE=actualE++[luE] := by
    simp only [allE,actualE,List.append_assoc]
  simpa only [split,List.mem_append,List.mem_singleton] using member

theorem actual_not_launch (en : EntR) (member : en ∈ actualE) :
    inLabR en≠.launch := by
  have nodup:=nodup_all
  have split : allE=actualE++[luE] := by
    simp only [allE,actualE,List.append_assoc]
  rw [split,List.map_append,List.map_singleton] at nodup
  intro equal
  have separate:=(List.nodup_append.mp nodup).2.2
  exact separate _ (List.mem_map_of_mem member) _ (List.mem_singleton_self _)
    (by change inLabR en=.launch;exact equal)

theorem actual_not_lu (en : EntR) (member : en ∈ actualE) : en.t≠luTileR := by
  intro equal
  have all : en ∈ allE := by
    have split : allE=actualE++[luE] := by
      simp only [allE,actualE,List.append_assoc]
    rw [split]
    exact List.mem_append_left _ member
  have incoming:=inFaceR en (faces_all en all).1
  have direction : en.ind=Tile.Checker.TreeStock.zm := by
    by_contra different
    rw [equal] at incoming
    simp only [luTileR,if_neg different] at incoming
    cases incoming
  apply actual_not_launch en member
  rw [inLabR,equal,direction]
  rfl

theorem map_actual (turn : Fin 4) (spell : LR → String)
    (terminal : PhysicalTile 3 String) (en : EntR) (member : en ∈ actualE) :
    tileMap turn spell terminal en.t=
      Coordinates.pull turn (plainTile turn (Tile.Construction.Passes.Lift.Lift1J.relabel spell
          en.t)) := by
  rw [tileMap,if_neg (actual_not_lu en member)]

/-- Original block annotation identifies an arbitrary full-tile map on the
actual emitted route. This is the existing source map proof, with no
restriction to a relabeling and no stock evaluation. -/
theorem routeM_map (M : PhysicalTile 3 LR → PhysicalTile 3 String) (n : Nat) :
    routeM M n=(routeR n).map (fun m => (m.1,M m.2)) ++
      [(Tile.Construction.Passes.Out.BtermLiftJ.P (-1,18,8),M luTileR)] := by
  have tail : eT.map (mvS M (sh32 ((n:Int)-1)))=
      (TR.map (txR (32*(n:Int)-32))).map (fun m => (m.1,M m.2)) := by
    rw [show 32*(n:Int)-32=32*((n:Int)-1) by ring,
      show eT=annotateR (31,1,0) TR from rfl,annotateR_mvS]
  have segments : segG eLo eW M n n=
      ((List.range n).reverse.flatMap (fun i =>
        (LoR (decide (i+1=n))++WR).map (txR (32*(i:Int))))).map
          (fun m => (m.1,M m.2)) := by
    rw [List.map_flatMap]
    simp only [segG]
    congr 1
    funext i
    rw [List.map_append,List.map_append,
      show eLo (decide (i+1=n))=annotateR (31,8,5) (LoR (decide (i+1=n))) from rfl,
      show eW=annotateR (30,8,5) WR from rfl,
      annotateR_mvS,annotateR_mvS,List.map_append]
  have head : headM M=HR.map (fun m => (m.1,M m.2)) ++
      [(Tile.Construction.Passes.Out.BtermLiftJ.P (-1,18,8),M luTileR)] := by
    simp only [headM,List.map_append,List.map_cons,List.map_nil]
    rw [show eH=annotateR (-1,8,5) HR from rfl,annotateR_mvS,
      List.map_congr_left (fun m _ => Tile.Construction.Passes.Lift.PaintLiftRoute.txR_zero m),
          List.map_id']
    rfl
  rw [routeM,tail,segments,head,routeR,List.map_append,List.map_append]
  simp only [List.append_assoc]

theorem source_shape (turn : Fin 4) (spell : LR → String)
    (terminal : PhysicalTile 3 String) (n : Nat) :
    routeM (tileMap turn spell terminal) n=
      ((routeR n).map (Tile.Construction.Passes.Lift.Lift1J.relabelMove spell)).map
        (fun m => (m.1,Coordinates.pull turn (plainTile turn m.2))) ++
      [(Tile.Construction.Passes.Out.BtermLiftJ.P (-1,18,8),
          Coordinates.pull turn (plainTile turn terminal))] := by
  rw [routeM_map,List.map_map]
  congr 1
  · apply List.map_congr_left
    intro m member
    obtain ⟨en,hen,same⟩ :=
        Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.routeR_actual n m member
    change (m.1,tileMap turn spell terminal m.2)=
      (m.1,Coordinates.pull turn (plainTile turn (Tile.Construction.Passes.Lift.Lift1J.relabel spell
          m.2)))
    rw [←same,map_actual turn spell terminal en hen]

/-- Source-local route checking includes every actual emitted tile and a
real complete handoff receiver. The terminal tile has no producer duty. -/
theorem good (S : System 3 String)
    (stock : S.tileSet=Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (glue : S.glue=Tile.Construction.Platform.TileNumbering.glue) (turn : Fin 4)
    (anchor : PhysicalTile 3 String) (member : anchor ∈ S.tileSet)
    (spell : LR → String) (terminal : PhysicalTile 3 String)
    (internal : ∀ en ∈ actualE,
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
          (Tile.Construction.Travel.TrvStationOrient.rot turn en.ind)
        (some (Tile.Construction.Frames.Frozen.label turn (spell (inLabR en))))=
        {plainTile turn (Tile.Construction.Passes.Lift.Lift1J.relabel spell en.t)})
    (last : Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
      (Tile.Construction.Travel.TrvStationOrient.rot turn Tile.Checker.TreeStock.zm)
      (some (Tile.Construction.Frames.Frozen.label turn (spell .launch)))={plainTile turn terminal})
    (n : Nat) (nonempty : 1≤n) :
    Tile.Construction.Passes.Out.BtermLiftJ.GoodRoute (Coordinates.system S turn anchor member)
        (BR n)
      (Tile.Construction.Passes.Out.BtermLiftJ.P ((31,1,0)+sh32 ((n:Int)-1)))
      (((routeR n).map (Tile.Construction.Passes.Lift.Lift1J.relabelMove spell)).map
        (fun m => (m.1,Coordinates.pull turn (plainTile turn m.2))) ++
      [(Tile.Construction.Passes.Out.BtermLiftJ.P (-1,18,8),
          Coordinates.pull turn (plainTile turn terminal))]) := by
  rw [←source_shape turn spell terminal n]
  apply Tile.Construction.Passes.Lift.LftCopyReceiver.SourceGeometry.good_routeM
  · intro en hen next hnext different face
    rw [map_actual turn spell terminal en hen]
    rcases all_entries next hnext with actual | rfl
    · rw [map_actual turn spell terminal next actual]
      apply StationGeometry.receiver S stock glue turn anchor member _ _ _ (spell (inLabR next))
      · simp only [Tile.Construction.Passes.Lift.Lift1J.relabel,face,Option.map_some]
      · simpa only [Direction.opposite_opposite] using internal next actual
    · simp only [tileMap,luE,if_pos rfl]
      apply StationGeometry.receiver S stock glue turn anchor member _ _ _ (spell .launch)
      · change en.t Tile.Checker.TreeStock.zm.opposite=some .launch at face
        exact congrArg (Option.map spell) face
      · exact last
  · intro en hen d different blank
    rw [map_actual turn spell terminal en hen]
    apply StationGeometry.blank S turn anchor member
    simp only [Tile.Construction.Passes.Lift.Lift1J.relabel,blank,Option.map_none]
  · exact nonempty

end Tile.Construction.Passes.Lift.LftCopyRegistration.RouteGeometry

namespace Tile.Construction.Passes.Lift.LftCopyRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Tower.PredCell

open Tile.Construction.Select.SeamLifts (Admitted admit_birth)

theorem copy0_launch_fibre (turn : Fin 4) (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
    (mode : Bool) :
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
      (Tile.Construction.Travel.TrvStationOrient.rot turn Tile.Checker.TreeStock.zm)
      (some
          (Tile.Construction.Frames.Frozen.label turn
          (Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p 0 mode)))=
      {plainTile turn (Tile.Construction.Passes.Lift.PaintLiftPass.copyLU p.flip 1 mode)} := by
  have same:=Option.some.inj (Tile.Construction.Passes.Lift.PaintLiftCopy.copyLU_zm_lift3 p mode)
  change Tile.Construction.Passes.Lift.CopyFamily.copySpell 1 mode
    (Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell
        (.lo p.flip Tile.Construction.Passes.Lift.CopyFamily.identityState 3))=
      Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p 0 mode at same
  have h:=copy_lu_fibre turn p.flip 1 mode
  rw [same] at h
  exact h

theorem copy_launch_fibre (turn : Fin 4) (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
    (pass : Fin 2) (mode : Bool) :
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
      (Tile.Construction.Travel.TrvStationOrient.rot turn Tile.Checker.TreeStock.zm)
      (some
          (Tile.Construction.Frames.Frozen.label turn
          (Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p pass mode)))=
      {plainTile turn (copyTerminal p pass mode)} := by
  by_cases zero : pass.val=0
  · have equal : pass=0:=Fin.ext zero
    subst pass
    simpa only [copyTerminal,Fin.val_zero,ite_true] using copy0_launch_fibre turn p mode
  · have equal : pass=1:=Fin.ext (by omega)
    subst pass
    have h:=Tile.Construction.Passes.Lift.LftCopyReceiver.Terminal.copy1_launch_fibre turn p mode
    have fixed : Tile.Construction.Travel.TrvStationOrient.rot turn Tile.Checker.TreeStock.zm=
        Tile.Checker.TreeStock.zm := by fin_cases turn <;> rfl
    cases mode <;>
      simpa only [fixed,copyTerminal,Fin.val_one,if_neg (by decide : ¬(1:Nat)=0),
        Bool.false_eq_true,if_false,if_true,plainTile_eq,
        Tile.Construction.Passes.Delay.DepositTravelBoundary.renderedLU,
            Tile.Construction.Passes.Delay.DepositTravelBoundary.initialLU,
        Tile.Construction.Passes.Delay.DepositTravelBoundary.travelMode] using h

/-- Both original COPY returns keep pass/mode and the real terminal
receiver: COPY1 for pass0 and the original TRAVEL initial LU for pass1. -/
theorem copy_route_good (S : System 3 String)
    (stock : S.tileSet=Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (glue : S.glue=Tile.Construction.Platform.TileNumbering.glue) (turn : Fin 4)
    (anchor : PhysicalTile 3 String) (member : anchor ∈ S.tileSet)
    (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (pass : Fin 2) (mode : Bool) (n : Nat)
        (nonempty : 1≤n) :
    Tile.Construction.Passes.Out.BtermLiftJ.GoodRoute (Coordinates.system S turn anchor member)
      (Tile.Construction.Passes.Lift.Lift1RouteJ.BR n)
      (Tile.Construction.Passes.Out.BtermLiftJ.P ((31,1,
          0)+Tile.Construction.Passes.Lift.Lift1RouteJ.sh32 ((n:Int)-1)))
      (((Tile.Construction.Passes.Lift.Lift1RouteJ.routeR n).map
          (Tile.Construction.Passes.Lift.Lift1J.relabelMove
        (Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
            (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p pass mode)))).map
        (fun m => (m.1,Coordinates.pull turn (plainTile turn m.2))) ++
      [(Tile.Construction.Passes.Out.BtermLiftJ.P (-1,18,8),Coordinates.pull turn
        (plainTile turn (copyTerminal p pass mode)))]) := by
  apply RouteGeometry.good S stock glue turn anchor member
  · intro en hen
    simpa only [plainTile_eq,Tile.Construction.Passes.Lift.LftCopyGrammar.copyRouteTile] using
      Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily.star_copy_route p pass mode en hen
          turn
  · exact copy_launch_fibre turn p pass mode
  · exact nonempty

theorem lift_source (word : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (live : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
      (Engine.finalState .lift1 word.bits)=some key)
    (turn : Fin 4) (nonempty : word.bits≠[]) :
    (SourcePiece.lift1 word p key live).moves turn =
      framed turn (liftStations word p ++
        Tile.Construction.Passes.Lift.Lft1Shear.shearMoves
          (Tile.Construction.Passes.Lift.Lft1Route.routePieceN p key word.bits.length)) := by
  simp only [SourcePiece.moves]
  rw [Tile.Construction.Passes.Lift.Lift1J.shearedPass_source p key word.bits nonempty]
  rfl

theorem copy_source (word : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity)
    (pass : Fin 2) (mu : Bool) (turn : Fin 4) (nonempty : word.bits≠[]) :
    (SourcePiece.copy word p pass mu).moves turn =
      framed turn (Tile.Construction.Passes.Lift.PaintLiftCopy.copyStationsAt p pass mu 0
          word.bits ++
        (Tile.Construction.Passes.Lift.Lift1RouteJ.routeR word.bits.length).map
          (Tile.Construction.Passes.Lift.Lift1J.relabelMove
            (Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
                (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p pass mu)))) := by
  simp only [SourcePiece.moves]
  rw [Tile.Construction.Passes.Lift.PaintLiftCopy.copy_pass_eq p pass mu word.bits nonempty]
  rfl

/-- An original pass index selects a particular original driver station,
with its exact global offset and local ordinal. The state witness comes
from the original stations recursion, rather than a new reachability field. -/
theorem pass_ordinal (D : Tile.Construction.Passes.Driver.Driver 3 String) :
    ∀ (bits : List Bool) (state : D.State) (i : Nat)
      (bound : i < (Tile.Construction.Passes.Lift.Lift1J.passMoves D state bits).length),
    ∃ (t : D.State × Bool × List Bool), t ∈ D.stations state bits ∧
      ∃ (pre : List StringMove) (j : Nat),
        j < (D.placed t.1 t.2.1 t.2.2.length).length ∧
        Tile.Construction.Passes.Lift.Lift1J.passMoves D state bits =
          pre ++ D.placed t.1 t.2.1 t.2.2.length ++
            Tile.Construction.Passes.Lift.Lift1J.passMoves D (D.step t.1 t.2.1) t.2.2 ∧
        i = pre.length+j ∧
        ((pre=[] ∧ t.2.2.length+1=bits.length) ∨
          ∃ oldState oldBit, ∀ m ∈ D.placed oldState oldBit (t.2.2.length+1),m ∈ pre) := by
  intro bits
  induction bits with
  | nil => intro state i bound; simp [Tile.Construction.Passes.Lift.Lift1J.passMoves] at bound
  | cons b bits ih =>
    intro state i bound
    by_cases here : i < (D.placed state b bits.length).length
    · refine ⟨(state,b,bits),List.mem_cons_self,[],i,here,?_,by simp,?_⟩
      · rfl
      · exact Or.inl ⟨rfl,by simp⟩
    · have next : i-(D.placed state b bits.length).length <
          (Tile.Construction.Passes.Lift.Lift1J.passMoves D (D.step state b) bits).length := by
        simp only [Tile.Construction.Passes.Lift.Lift1J.passMoves,List.length_append] at bound
        omega
      obtain ⟨t,member,pre,j,localBound,shape,index,old⟩ :=
        ih (D.step state b) (i-(D.placed state b bits.length).length) next
      refine ⟨t,List.mem_cons_of_mem _ member,
        D.placed state b bits.length ++ pre,j,localBound,?_,?_,?_⟩
      · simp only [Tile.Construction.Passes.Lift.Lift1J.passMoves,shape,List.append_assoc]
      · simp only [List.length_append]
        omega
      · right
        rcases old with ⟨empty,length⟩ | ⟨oldState,oldBit,old⟩
        · refine ⟨state,b,?_⟩
          intro m hm
          rw [length] at hm
          exact List.mem_append_left _ hm
        · exact ⟨oldState,oldBit,fun m hm => List.mem_append_right _ (old m hm)⟩

/-- The final station's retained state yields the actual final control.
Only the original driver recursion is used. -/
theorem station_final_state (D : Tile.Construction.Passes.Driver.Driver 3 String) :
    ∀ (bits : List Bool) (state : D.State) (t : D.State × Bool × List Bool),
      t ∈ D.stations state bits → t.2.2=[] →
      bits.foldl D.step state=D.step t.1 t.2.1 := by
  intro bits
  induction bits with
  | nil => intro state t member; simp only [Tile.Construction.Passes.Driver.Driver.stations,
              List.not_mem_nil] at member
  | cons b bits ih =>
    intro state t member empty
    simp only [Tile.Construction.Passes.Driver.Driver.stations,List.mem_cons] at member
    rcases member with rfl | member
    · simp only at empty
      subst bits
      rfl
    · exact ih (D.step state b) t member empty

theorem initial_parent_position (n k : Nat) (length : k+1=n)
    (p : Tile.Construction.Passes.Lift.Lift1J.Parity) :
    let v:=Tile.Construction.Passes.Out.BtermLiftJ.P (32*((n:Int)-1),0,0)
    let D:=Tile.Construction.Passes.Lift.Lift1J.liftDriver
        (Tile.Construction.Passes.Lift.Lift1J.relabel Tile.Construction.Passes.Lift.Lift1J.spellG) p
        v
    Position.translate (D.origin k) (Position.translate v
        (Tile.Construction.Passes.Out.BtermLiftJ.P Tile.Construction.Passes.Lift.Lift1J.parentC))=
      Tile.Construction.Passes.Out.BtermLiftJ.P Tile.Construction.Passes.Lift.Lift1J.parentC := by
  have cast : (n:Int)=(k:Int)+1 := by exact_mod_cast length.symm
  funext axis
  simp only [Position.translate_apply,Tile.Construction.Passes.Driver.Driver.origin_apply]
  fin_cases axis <;>
    simp [Tile.Construction.Passes.Lift.Lift1J.liftDriver,Tile.Construction.Passes.Out.BtermLiftJ.P,
        Tile.Construction.Passes.Lift.Lift1J.parentC,cast] <;> ring

theorem lift_placed_head (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (v : Position 3)
    (state : Tile.Construction.Passes.Lift.Lft1Control.State) (bit : Bool) (k : Nat) :
    let D:=Tile.Construction.Passes.Lift.Lift1J.liftDriver
        (Tile.Construction.Passes.Lift.Lift1J.relabel Tile.Construction.Passes.Lift.Lift1J.spellG) p
        v
    (D.placed state bit k).head?=
      some (translateMove (D.origin k) (D.first state bit)) := by
  obtain ⟨en,head,cell,tile⟩ :=
    (Tile.Construction.Passes.Lift.Lift1J.allShapes p bit
        (Tile.Construction.Passes.Lift.Lft1Control.written state bit)).head
  simp only [Tile.Construction.Passes.Driver.Driver.placed,
      Tile.Construction.Passes.Lift.Lift1J.liftDriver,List.head?_map,
    head,Option.map_some,cell,tile]

/-- The remaining original source begins at the complete next LU, or at
its actual keyed route head in the terminal station. -/
theorem lift_following_head (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
    (v : Position 3)
    (state : Tile.Construction.Passes.Lift.Lft1Control.State) (bit : Bool) (suffix : List Bool)
    (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey) (n : Nat) (positive : 0<n)
    (anchor : v=Tile.Construction.Passes.Out.BtermLiftJ.P (32*((n:Int)-1),0,0)) :
    let D:=Tile.Construction.Passes.Lift.Lift1J.liftDriver
        (Tile.Construction.Passes.Lift.Lift1J.relabel Tile.Construction.Passes.Lift.Lift1J.spellG) p
        v
    (Tile.Construction.Passes.Lift.Lift1J.passMoves D (D.step state bit) suffix ++
      Tile.Construction.Passes.Lift.Lft1Shear.shearMoves
          (Tile.Construction.Passes.Lift.Lft1Route.routePieceN p key n)).head?=
      some (translateMove (Position.translate (D.origin suffix.length) v)
        (liftEnd p state bit key (decide (suffix=[])))) := by
  cases suffix with
  | nil =>
    simp only [Tile.Construction.Passes.Lift.Lift1J.passMoves,List.nil_append,List.length_nil,
      decide_true,liftEnd,if_true]
    rw [Tile.Construction.Passes.Lift.PaintLiftRoute.route_head p key n positive]
    congr 1
    apply Prod.ext
    · change Tile.Construction.Passes.Out.BtermLiftJ.P
          ((Tile.Construction.Passes.Lift.Lift1RouteJ.headE Tile.Construction.Passes.Lift.Lift1RouteJ.eT).c+Tile.Construction.Passes.Lift.Lift1RouteJ.sh32 ((n:Int)-1))=_
      have headCell : (Tile.Construction.Passes.Lift.Lift1RouteJ.headE
          Tile.Construction.Passes.Lift.Lift1RouteJ.eT).c=(31,2,0) := rfl
      rw [headCell]
      subst v
      funext axis
      fin_cases axis <;>
        simp [Tile.Construction.Passes.Lift.Lift1RouteJ.sh32,
            Tile.Construction.Passes.Driver.Driver.origin_zero,
          Tile.Construction.Passes.Out.BtermLiftJ.P,translateMove,Position.translate] <;> ring
    · rfl
  | cons b rest =>
    let D:=Tile.Construction.Passes.Lift.Lift1J.liftDriver
        (Tile.Construction.Passes.Lift.Lift1J.relabel Tile.Construction.Passes.Lift.Lift1J.spellG) p
        v
    have head:=lift_placed_head p v (Tile.Construction.Passes.Lift.Lft1Control.step state bit) b
        rest.length
    change (D.placed (D.step state bit) b rest.length).head?=
      some (translateMove (D.origin rest.length) (D.first (D.step state bit) b)) at head
    change (D.placed (D.step state bit) b rest.length ++ _ ++ _).head?=_
    rw [List.append_assoc,List.head?_append,head]
    simp only [Option.some_or,List.length_cons,List.cons_ne_nil,decide_false,liftEnd,if_false]
    congr 1
    have first:=Tile.Construction.Passes.Lift.Lift1J.first_source p v
        (Tile.Construction.Passes.Lift.Lft1Control.step state bit) b
    change D.first (D.step state bit) b=_ at first
    rw [first]
    simp only [Bool.false_eq_true,if_false]
    apply Prod.ext
    · change Position.translate (D.origin rest.length)
          (Position.translate v (pos (-1) 1 1))=
        Position.translate (Position.translate (D.origin (rest.length+1)) v)
          (Tile.Construction.Passes.Out.BtermLiftJ.P (31,1,1))
      calc
        Position.translate (D.origin rest.length) (Position.translate v (pos (-1) 1 1)) =
            Position.translate (D.origin rest.length)
              (Position.translate (Tile.Construction.Passes.Out.BtermLiftJ.P (-32,0,0))
                (Position.translate v (Tile.Construction.Passes.Out.BtermLiftJ.P (31,1,1)))) := by
          rw [Tile.Construction.Passes.Lift.Lift1J.translate_P_shift]
          rfl
        _ = Position.translate (D.origin (rest.length+1))
              (Position.translate v (Tile.Construction.Passes.Out.BtermLiftJ.P (31,1,1))) :=
          (D.translate_origin_succ rest.length _).symm
        _ = Position.translate (Position.translate (D.origin (rest.length+1)) v)
              (Tile.Construction.Passes.Out.BtermLiftJ.P (31,1,1)) := by
          funext axis
          simp only [Position.translate_apply]
          omega
    · rfl

/-- An actual driver station writes any source cell present in each of
its original shapes. The control and remaining suffix come from the pass. -/
theorem pass_cell_member (F : PhysicalTile 3 Tile.Construction.Passes.Lift.Lift1J.GLab →
    PhysicalTile 3 String)
    (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (v : Position 3)
        (cell : Tile.Construction.Passes.Lift.Lift1J.Pt)
    (present : ∀ (state : Tile.Construction.Passes.Lift.Lft1Control.State) (bit : Bool),
      ∃ en ∈ Tile.Construction.Passes.Lift.Lift1J.ents p bit
          (Tile.Construction.Passes.Lift.Lft1Control.written state bit),en.c=cell) :
    ∀ (bits : List Bool) (state : Tile.Construction.Passes.Lift.Lft1Control.State) (column : Nat),
      column<bits.length →
      let D:=Tile.Construction.Passes.Lift.Lift1J.liftDriver F p v
      ∃ m ∈ Tile.Construction.Passes.Lift.Lift1J.passMoves D state bits,
        m.1=Position.translate (D.origin (bits.length-1-column))
          (Position.translate v (Tile.Construction.Passes.Out.BtermLiftJ.P cell)) := by
  intro bits
  induction bits with
  | nil => intro state column bound;simp at bound
  | cons bit bits ih =>
    intro state column bound
    let D:=Tile.Construction.Passes.Lift.Lift1J.liftDriver F p v
    cases column with
    | zero =>
      obtain ⟨en,member,coordinate⟩ := present state bit
      let m:=translateMove (D.origin bits.length)
        (translateMove v (Tile.Construction.Passes.Out.BtermLiftJ.P en.c,
            F
            (Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Passes.Lift.Lift1J.tag
            p state bit) en.t)))
      refine ⟨m,List.mem_append_left _ ?_,?_⟩
      · apply List.mem_map.mpr
        refine ⟨_,?_,rfl⟩
        exact List.mem_map_of_mem (List.mem_map_of_mem member)
      · simp only [List.length_cons,Nat.add_sub_cancel,Nat.sub_zero]
        change Position.translate (D.origin bits.length) (Position.translate v
            (Tile.Construction.Passes.Out.BtermLiftJ.P en.c))=_
        rw [coordinate]
    | succ column =>
      obtain ⟨m,member,coordinate⟩ := ih (Tile.Construction.Passes.Lift.Lft1Control.step state bit)
          column (by simp only [List.length_cons] at bound;omega)
      refine ⟨m,List.mem_append_right _ member,?_⟩
      have remaining : (bit::bits).length-1-(column+1)=bits.length-1-column := by
        simp only [List.length_cons]
        omega
      rw [remaining]
      exact coordinate

/-- The original driver origin depends only on its common geometric
shift, independently of which original spelling is used for full tiles. -/
theorem driver_origin_eq
    (F G : PhysicalTile 3 Tile.Construction.Passes.Lift.Lift1J.GLab → PhysicalTile 3 String)
    (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (v : Position 3) (k : Nat) :
    (Tile.Construction.Passes.Lift.Lift1J.liftDriver F p v).origin
        k=(Tile.Construction.Passes.Lift.Lift1J.liftDriver G p v).origin k := by
  funext axis
  rw [Tile.Construction.Passes.Driver.Driver.origin_apply,
      Tile.Construction.Passes.Driver.Driver.origin_apply]
  rfl

/-- The installed COPY word sequence is exactly its original identity-state
driver, at the same original right anchor. Every colour and tile is kept. -/
theorem copy_stations_driver (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
    (pass : Fin 2) (mode : Bool) :
    ∀ (bits : List Bool) (column : Nat) (v : Position 3),
      v=Tile.Construction.Passes.Out.BtermLiftJ.P (32*((column:Int)+bits.length-1),0,0) →
      Tile.Construction.Passes.Lift.PaintLiftCopy.copyStationsAt p pass mode column bits=
        Tile.Construction.Passes.Lift.Lift1J.passMoves
          (Tile.Construction.Passes.Lift.Lift1J.liftDriver
              (Tile.Construction.Passes.Lift.Lift1J.relabel
              (Tile.Construction.Passes.Lift.Lift1J.spellG2 pass mode)) p v)
          Tile.Construction.Passes.Lift.CopyFamily.identityState bits := by
  intro bits
  induction bits with
  | nil => intro column v anchor;rfl
  | cons bit bits ih =>
    intro column v anchor
    let D:=Tile.Construction.Passes.Lift.Lift1J.liftDriver
        (Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Passes.Lift.Lift1J.spellG2
        pass mode)) p v
    have first : D.placed Tile.Construction.Passes.Lift.CopyFamily.identityState bit bits.length=
        (Tile.Construction.Passes.Lift.CopyFamily.shearedStationPiece p pass mode bit).map
          (Tile.Construction.Passes.Lift.Lift1J.tx (32*(column:Int))) := by
      have template:=Tile.Construction.Passes.Lift.Lift1J.template_copy p pass mode v bit
      change D.template Tile.Construction.Passes.Lift.CopyFamily.identityState bit=_ at template
      change (D.template Tile.Construction.Passes.Lift.CopyFamily.identityState bit).map
          (translateMove (D.origin bits.length))=_
      rw [template,List.map_map]
      apply List.map_congr_left
      intro m member
      change translateMove (D.origin bits.length) (translateMove v m)=_
      rw [driver_origin_eq (Tile.Construction.Passes.Lift.Lift1J.relabel
          (Tile.Construction.Passes.Lift.Lift1J.spellG2 pass mode))
        (Tile.Construction.Passes.Lift.Lift1J.relabel Tile.Construction.Passes.Lift.Lift1J.spellG) p
            v bits.length]
      apply Tile.Construction.Passes.Lift.Lift1J.translate_tx p v bits.length (32*(column:Int)) m
      rw [anchor]
      funext axis
      fin_cases axis <;>
        simp [Tile.Construction.Passes.Out.BtermLiftJ.P,List.length_cons,Nat.cast_add,
            Nat.cast_one] <;> ring
    have step : D.step Tile.Construction.Passes.Lift.CopyFamily.identityState
        bit=Tile.Construction.Passes.Lift.CopyFamily.identityState :=
      Tile.Construction.Passes.Lift.CopyFamily.identity_step bit
    change (Tile.Construction.Passes.Lift.CopyFamily.shearedStationPiece p pass mode bit).map
      (Tile.Construction.Passes.Lift.Lift1J.tx (32*(column:Int))) ++
        Tile.Construction.Passes.Lift.PaintLiftCopy.copyStationsAt p pass mode (column+1) bits=
      D.placed Tile.Construction.Passes.Lift.CopyFamily.identityState bit bits.length++
        Tile.Construction.Passes.Lift.Lift1J.passMoves D (D.step
            Tile.Construction.Passes.Lift.CopyFamily.identityState bit) bits
    rw [first,step]
    congr 1
    apply ih (column+1) v
    rw [anchor]
    funext axis
    fin_cases axis <;>
      simp [Tile.Construction.Passes.Out.BtermLiftJ.P,List.length_cons,Nat.cast_add,
          Nat.cast_one] <;> ring

/-- Every state reached by the original COPY driver is its original
absorbing identity control. This is an induction over the source word. -/
theorem copy_station_identity (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
    (pass : Fin 2) (mode : Bool)
    (v : Position 3) :
    ∀ (bits : List Bool) (t : Tile.Construction.Passes.Lift.Lft1Control.State × Bool × List Bool),
      t ∈ (Tile.Construction.Passes.Lift.Lift1J.liftDriver
          (Tile.Construction.Passes.Lift.Lift1J.relabel
          (Tile.Construction.Passes.Lift.Lift1J.spellG2 pass mode)) p v).stations
        Tile.Construction.Passes.Lift.CopyFamily.identityState bits →
            t.1=Tile.Construction.Passes.Lift.CopyFamily.identityState := by
  have absorbing : ∀ (D : Tile.Construction.Passes.Driver.Driver 3 String) (s : D.State),
      (∀ bit,D.step s bit=s) →
      ∀ (bits : List Bool) (t : D.State × Bool × List Bool),
        t ∈ D.stations s bits → t.1=s := by
    intro D s step bits
    induction bits with
    | nil => intro t member;simp only [Tile.Construction.Passes.Driver.Driver.stations,
                List.not_mem_nil] at member
    | cons bit bits ih =>
      intro t member
      rw [Tile.Construction.Passes.Driver.Driver.stations_cons,List.mem_cons] at member
      rcases member with rfl | member
      · rfl
      · rw [step] at member
        exact ih t member
  exact absorbing
    (Tile.Construction.Passes.Lift.Lift1J.liftDriver (Tile.Construction.Passes.Lift.Lift1J.relabel
        (Tile.Construction.Passes.Lift.Lift1J.spellG2 pass mode)) p v)
    Tile.Construction.Passes.Lift.CopyFamily.identityState
        Tile.Construction.Passes.Lift.CopyFamily.identity_step

theorem copy_placed_shape (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (pass : Fin 2)
    (mode : Bool)
    (v : Position 3) (bit : Bool) (k : Nat) :
    let D:=Tile.Construction.Passes.Lift.Lift1J.liftDriver
        (Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Passes.Lift.Lift1J.spellG2
        pass mode)) p v
    D.placed Tile.Construction.Passes.Lift.CopyFamily.identityState bit k=
      ((Tile.Construction.Passes.Lift.Lift1J.ents p bit bit).map (fun en =>
        (Tile.Construction.Passes.Out.BtermLiftJ.P en.c,
            Tile.Construction.Passes.Lift.LftCopyGrammar.copyStationTile p pass mode bit en))).map
        (translateMove (Position.translate (D.origin k) v)) := by
  simp only [Tile.Construction.Passes.Driver.Driver.placed,
      Tile.Construction.Passes.Lift.Lift1J.liftDriver,
      Tile.Construction.Passes.Lift.CopyFamily.identity_written,
    Tile.Construction.Passes.Lift.LftCopyGrammar.copyStationTile,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro en member
  exact Prod.ext (Position.translate_translate _ _ _) rfl

theorem placed_cell_member
    (F : PhysicalTile 3 Tile.Construction.Passes.Lift.Lift1J.GLab → PhysicalTile 3 String)
    (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (v : Position 3)
        (state : Tile.Construction.Passes.Lift.Lft1Control.State)
    (bit : Bool) (k : Nat) (cell : Tile.Construction.Passes.Lift.Lift1J.Pt)
    (present : ∃ en∈Tile.Construction.Passes.Lift.Lift1J.ents p bit
        (Tile.Construction.Passes.Lift.Lft1Control.written state bit),en.c=cell) :
    let D:=Tile.Construction.Passes.Lift.Lift1J.liftDriver F p v
    ∃ m∈D.placed state bit k,m.1=Position.translate (D.origin k)
      (Position.translate v (Tile.Construction.Passes.Out.BtermLiftJ.P cell)) := by
  let D:=Tile.Construction.Passes.Lift.Lift1J.liftDriver F p v
  obtain ⟨en,member,coordinate⟩ := present
  let m:=translateMove (D.origin k)
    (translateMove v (Tile.Construction.Passes.Out.BtermLiftJ.P en.c,
        F (Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Passes.Lift.Lift1J.tag p
        state bit) en.t)))
  refine ⟨m,?_,?_⟩
  · apply List.mem_map.mpr
    refine ⟨_,?_,rfl⟩
    exact List.mem_map_of_mem (List.mem_map_of_mem member)
  · change Position.translate (D.origin k) (Position.translate v
      (Tile.Construction.Passes.Out.BtermLiftJ.P en.c))=_
    rw [coordinate]

theorem copy_parent_member (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (pass : Fin 2)
    (mode : Bool)
    (v : Position 3) (state : Tile.Construction.Passes.Lift.Lft1Control.State) (bit : Bool)
        (k : Nat) :
    let D:=Tile.Construction.Passes.Lift.Lift1J.liftDriver
        (Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Passes.Lift.Lift1J.spellG2
        pass mode)) p v
    ∃ m∈D.placed state bit (k+1),m.1=Position.translate (D.origin k)
      (Position.translate v (Tile.Construction.Passes.Out.BtermLiftJ.P
          Tile.Construction.Passes.Lift.Lift1J.parentC)) := by
  let D:=Tile.Construction.Passes.Lift.Lift1J.liftDriver
      (Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Passes.Lift.Lift1J.spellG2
      pass mode)) p v
  obtain ⟨en,last,cell⟩ := (Tile.Construction.Passes.Lift.Lift1J.allShapes p bit
      (Tile.Construction.Passes.Lift.Lft1Control.written state bit)).last
  obtain ⟨m,member,coordinate⟩ := placed_cell_member
    (Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Passes.Lift.Lift1J.spellG2 pass
        mode)) p v state bit (k+1) (31,1,0)
    ⟨en,List.mem_of_getLast? last,cell⟩
  refine ⟨m,member,?_⟩
  rw [coordinate,D.translate_origin_succ]
  change Position.translate (D.origin k)
    (Position.translate (Tile.Construction.Passes.Out.BtermLiftJ.P (-32,0,0))
      (Position.translate v (Tile.Construction.Passes.Out.BtermLiftJ.P (31,1,0))))=_
  rw [Tile.Construction.Passes.Lift.Lift1J.translate_P_shift]
  rfl

theorem copy_placed_head (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (pass : Fin 2)
    (mode : Bool)
    (v : Position 3) (bit : Bool) (k : Nat) :
    let D:=Tile.Construction.Passes.Lift.Lift1J.liftDriver
        (Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Passes.Lift.Lift1J.spellG2
        pass mode)) p v
    (D.placed Tile.Construction.Passes.Lift.CopyFamily.identityState bit k).head?=
      some (translateMove (D.origin k)
        (translateMove v (Tile.Construction.Passes.Out.BtermLiftJ.P (-1,1,1),
            Tile.Construction.Passes.Lift.PaintLiftPass.copyLU p pass mode))) := by
  let D:=Tile.Construction.Passes.Lift.Lift1J.liftDriver
      (Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Passes.Lift.Lift1J.spellG2
      pass mode)) p v
  have template:=Tile.Construction.Passes.Lift.Lift1J.template_copy p pass mode v bit
  change D.template Tile.Construction.Passes.Lift.CopyFamily.identityState bit=_ at template
  change ((D.template Tile.Construction.Passes.Lift.CopyFamily.identityState bit).map
      (translateMove (D.origin k))).head?=_
  rw [template,List.head?_map,List.head?_map,
      Tile.Construction.Passes.Lift.PaintLiftCopy.copy_station_head]
  rfl

theorem copy_route_head (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (pass : Fin 2)
    (mode : Bool) (n : Nat) :
    ((Tile.Construction.Passes.Lift.Lift1RouteJ.routeR n).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove
      (Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
          (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p pass mode)))).head?=
      some (Tile.Construction.Passes.Lift.Lift1RouteJ.mvS
        (Tile.Construction.Passes.Lift.Lift1J.relabel
            (Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
            (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p pass mode)))
        (Tile.Construction.Passes.Lift.Lift1RouteJ.sh32 ((n:Int)-1))
            (Tile.Construction.Passes.Lift.Lift1RouteJ.headE
            Tile.Construction.Passes.Lift.Lift1RouteJ.eT)) := by
  let spell:=Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
      (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p pass mode)
  have head:=Tile.Construction.Passes.Lift.PaintLiftCopy.route_head_gen spell n
  rw [List.head?_append] at head
  cases original : ((Tile.Construction.Passes.Lift.Lift1RouteJ.routeR n).map
      (Tile.Construction.Passes.Lift.Lift1J.relabelMove spell)).head? with
  | none =>
    rw [original] at head
    simp only [Option.none_or,List.head?_cons,Option.some.injEq] at head
    have y:=congrArg (fun m : StringMove => m.1 1) head
    have cell : (Tile.Construction.Passes.Lift.Lift1RouteJ.headE
        Tile.Construction.Passes.Lift.Lift1RouteJ.eT).c=(31,2,0) := rfl
    have impossible : (18:Int)=2 := by
      simpa only [Tile.Construction.Passes.Lift.Lift1RouteJ.mvS,cell,
          Tile.Construction.Passes.Lift.Lift1RouteJ.sh32,Tile.Construction.Passes.Out.BtermLiftJ.P,
        Matrix.cons_val_one,Matrix.cons_val_zero,Prod.fst_add,Prod.snd_add,Int.add_zero] using y
    norm_num at impossible
  | some m =>
    rw [original] at head
    simpa only [Option.some_or] using head

/-- COPY's original remaining word starts at its actual full next LU;
the final suffix instead starts at its own coloured keyed-route head. -/
theorem copy_following_head (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (pass : Fin 2)
    (mode : Bool)
    (v : Position 3) (suffix : List Bool) (n : Nat)
    (anchor : v=Tile.Construction.Passes.Out.BtermLiftJ.P (32*((n:Int)-1),0,0)) :
    let D:=Tile.Construction.Passes.Lift.Lift1J.liftDriver
        (Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Passes.Lift.Lift1J.spellG2
        pass mode)) p v
    (Tile.Construction.Passes.Lift.Lift1J.passMoves D
        Tile.Construction.Passes.Lift.CopyFamily.identityState suffix++
      (Tile.Construction.Passes.Lift.Lift1RouteJ.routeR n).map
          (Tile.Construction.Passes.Lift.Lift1J.relabelMove
        (Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
            (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p pass mode)))).head?=
      some (translateMove (Position.translate (D.origin suffix.length) v)
        (copyEnd p pass mode (decide (suffix=[])))) := by
  let D:=Tile.Construction.Passes.Lift.Lift1J.liftDriver
      (Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Passes.Lift.Lift1J.spellG2
      pass mode)) p v
  cases suffix with
  | nil =>
    simp only [Tile.Construction.Passes.Lift.Lift1J.passMoves,List.nil_append,List.length_nil,
        decide_true,copyEnd,if_true]
    rw [copy_route_head]
    congr 1
    apply Prod.ext
    · have cell : (Tile.Construction.Passes.Lift.Lift1RouteJ.headE
        Tile.Construction.Passes.Lift.Lift1RouteJ.eT).c=(31,2,0) := rfl
      change Tile.Construction.Passes.Out.BtermLiftJ.P
          ((Tile.Construction.Passes.Lift.Lift1RouteJ.headE
          Tile.Construction.Passes.Lift.Lift1RouteJ.eT).c+
        Tile.Construction.Passes.Lift.Lift1RouteJ.sh32 ((n:Int)-1))=_
      rw [cell]
      subst v
      funext axis
      fin_cases axis <;>
        simp [Tile.Construction.Passes.Lift.Lift1RouteJ.sh32,
            Tile.Construction.Passes.Driver.Driver.origin_zero,
          Tile.Construction.Passes.Out.BtermLiftJ.P,translateMove,Position.translate] <;> ring
    · rfl
  | cons bit bits =>
    have head:=copy_placed_head p pass mode v bit bits.length
    change (D.placed Tile.Construction.Passes.Lift.CopyFamily.identityState bit bits.length).head?=_
        at head
    change (D.placed Tile.Construction.Passes.Lift.CopyFamily.identityState bit
        bits.length++_++_).head?=_
    rw [List.append_assoc,List.head?_append,head]
    simp only [Option.some_or,List.length_cons,List.cons_ne_nil,decide_false,
      copyEnd,Bool.false_eq_true,if_false]
    congr 1
    apply Prod.ext
    · change Position.translate (D.origin bits.length)
        (Position.translate v (Tile.Construction.Passes.Out.BtermLiftJ.P (-1,1,1)))=
        Position.translate (Position.translate (D.origin (bits.length+1)) v)
            (Tile.Construction.Passes.Out.BtermLiftJ.P (31,1,1))
      calc
        _ = Position.translate (D.origin bits.length)
            (Position.translate (Tile.Construction.Passes.Out.BtermLiftJ.P (-32,0,0))
              (Position.translate v (Tile.Construction.Passes.Out.BtermLiftJ.P (31,1,1)))) := by
          rw [Tile.Construction.Passes.Lift.Lift1J.translate_P_shift]
          rfl
        _ = Position.translate (D.origin (bits.length+1))
            (Position.translate v (Tile.Construction.Passes.Out.BtermLiftJ.P (31,1,1))) :=
          (D.translate_origin_succ bits.length _).symm
        _ = _ := by
          funext axis
          simp only [Position.translate_apply]
          omega
    · rfl

/-- A bond to the original one-face LU stand-in pins the sender's exact
last cell. This reference is used for geometry only; actual receivers
remain complete original source tiles. -/
theorem last_position (moves : List StringMove) (label : String)
    (chain : Tile.Construction.Passes.Lift.PaintChain.BondChain
      (moves++[(Tile.Construction.Passes.Out.BtermLiftJ.P (-1,18,8),
        fun e => if e=Tile.Checker.TreeStock.zm then some label else none)]))
    (a : StringMove) (last : moves.getLast?=some a) :
    a.1=Tile.Construction.Passes.Out.BtermLiftJ.P (-1,18,7) := by
  obtain ⟨e,neighbor,positive⟩ := Tile.Construction.Passes.Lift.PaintChain.BondChain.last_bonds _ _
      a chain last
  obtain ⟨l,_,receives⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ positive
  have opposite : e.opposite=Tile.Checker.TreeStock.zm := by
    by_contra different
    simp only [if_neg different] at receives
    cases receives
  have direction : e=Tile.Checker.TreeStock.zp := by
    have h:=congrArg Direction.opposite opposite
    have flip : (Tile.Checker.TreeStock.zm : Direction 3).opposite=
        Tile.Checker.TreeStock.zp := by decide
    simpa only [Direction.opposite_opposite,flip] using h
  subst e
  calc
    a.1 = nbr (nbr a.1 Tile.Checker.TreeStock.zp) Tile.Checker.TreeStock.zm :=
      (nbr_nbr_opposite a.1 Tile.Checker.TreeStock.zp).symm
    _ = nbr (Tile.Construction.Passes.Out.BtermLiftJ.P (-1,18,8)) Tile.Checker.TreeStock.zm := by
        rw [neighbor]
    _ = Tile.Construction.Passes.Out.BtermLiftJ.P (-1,18,7) := by
      funext axis
      fin_cases axis <;> rfl

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Platform.Construction.simulator

/-- A checked local source step is consumed at the actual raw birth. The
only blocked cells used here must already belong to this occurrence's
original predecessor/needs/strict-prefix cut. -/
theorem good_node {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (B : Finset (Position 3)) (pred : Position 3) (next : StringMove)
    (prior : pred ∈ (AuthSource.outgoing r : AuthSource code hcode hseed).Blk)
    (blocked : ∀ q ∈ B,q ∈ (AuthSource.outgoing r : AuthSource code hcode hseed).Blk)
    (good : Tile.Construction.Passes.Out.BtermLiftJ.GoodStep (simulator code hcode hseed) B
      pred (r.position,r.tile) next) :
    ((history.placement c).position,(history.placement c).tile)=next := by
  obtain ⟨position,stock,positive,fresh⟩ := Tile.Construction.Select.InteriorLift.birth_contact T c
      hc a ha parent
  rw [registered] at position positive fresh
  let e:=(raw.parent c).direction.opposite
  change (history.placement c).position=nbr r.position e at position
  change 0<bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
      (history.placement c).tile e at positive
  have candidate : (history.placement c).tile ∈
      incomingTiles (simulator code hcode hseed) r.tile e := by
    rw [mem_incomingTiles,Tile.Construction.Platform.Construction.simulator_stock]
    refine ⟨stock,?_⟩
    change 0<(simulator code hcode hseed).glue.interactionLaw.strength
      ((history.placement c).tile e.opposite) (r.tile e)
    rw [Tile.Construction.Platform.Construction.simulator_glue,
        Tile.Construction.Platform.TileNumbering.glue.interactionLaw.symmetric]
    exact positive
  obtain ⟨out,edge,receivers,other⟩ := good
  have forward : e=out := by
    by_contra different
    rcases other e different with back | occupied | empty
    · apply fresh
      rw [position,back]
      exact prior
    · apply fresh
      rw [position]
      exact blocked _ occupied
    · rw [empty] at candidate
      exact Finset.notMem_empty _ candidate
  rw [forward,receivers,Finset.mem_singleton] at candidate
  exact Prod.ext (position.trans (by rw [forward];exact edge)) candidate

/-- Only moves strictly before the actual occurrence index enter the cut.
In particular, route guides will be obtained from earlier station blocks. -/
theorem prefix_blocked (r : Occurrence) (m : StringMove)
    (member : m ∈ (r.source.moves r.frame.turn).take r.index.val) :
    r.frame.place m.1 ∈ (AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
  unfold AuthSource.Blk
  apply List.mem_cons_of_mem
  apply List.mem_append_right
  change r.frame.place m.1 ∈
    ((r.source.moves r.frame.turn).take r.index.val).map (fun x => r.frame.place x.1)
  exact List.mem_map_of_mem member

/-- The read, exit and head-stop cells are the original literal strip;
no completed future pass is used as an occupancy witness. -/
theorem strip_blocked (r : Occurrence) (need :
    Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.Need)
    (member : need ∈ Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.strip r.source.context.word
        r.frame) :
    need.position ∈ (AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
  unfold AuthSource.Blk
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  simpa only [Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.stage,
      Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.needs,
    Option.elim_some] using
        (List.mem_map_of_mem (f:=Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.Need.position)
        member)

/-- The original entry-parent need remains available even after ordinal
zero; it is not replaced by a presumed future source writer. -/
theorem parent_strip_blocked (r : Occurrence) :
    r.frame.place (pos (-1) 1 0) ∈
      (AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
  apply strip_blocked r ⟨.parent,r.frame.place (pos (-1) 1 0)⟩
  unfold Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.strip
  exact List.mem_append_right _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

/-- Station read and exit blockers are the literal inherited strip at the
actual source column. This statement introduces no future writer. -/
theorem guards_blocked (r : Occurrence) (word : WordVersion)
    (context : r.source.context.word=word) (column : Fin word.bits.length)
    (q : Position 3)
    (member : q ∈ Tile.Construction.Passes.Lift.Lift1J.guardSet (word.bits.get column)
      (decide (column.val+1=word.bits.length))) :
    r.frame.place (Position.translate (columnOrigin word.bits.length column.val) q) ∈
      (AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
  simp only [Tile.Construction.Passes.Lift.Lift1J.guardSet,Finset.mem_insert,Finset.mem_singleton]
      at member
  rcases member with rfl | rfl
  · have coordinate : Tile.Construction.Passes.Out.BtermLiftJ.P
      (Tile.Construction.Passes.Lift.Lift1J.readGuardC (word.bits.get column))=
        Tile.Construction.Passes.Delay.Driver.readGuard (word.bits.get column) := by
      cases word.bits.get column <;> rfl
    rw [coordinate]
    apply strip_blocked r ⟨.read column.val (word.bits.get column),
      r.frame.place (Position.translate (columnOrigin word.bits.length column.val)
        (Tile.Construction.Passes.Delay.Driver.readGuard (word.bits.get column)))⟩
    rw [context]
    unfold Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.strip
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    exact ⟨column,List.mem_finRange _,List.mem_cons_self⟩
  · have coordinate : Tile.Construction.Passes.Out.BtermLiftJ.P
        (Tile.Construction.Passes.Lift.Lift1J.exitGuardC (decide (column.val+1=word.bits.length)))=
        Tile.Construction.Passes.Delay.Driver.exitGuard (decide
            (column.val+1=word.bits.length)) := by
      cases decide (column.val+1=word.bits.length) <;> rfl
    rw [coordinate]
    apply strip_blocked r ⟨.exit column.val (decide (column.val+1=word.bits.length)),
      r.frame.place (Position.translate (columnOrigin word.bits.length column.val)
        (Tile.Construction.Passes.Delay.Driver.exitGuard (decide (column.val+1=word.bits.length))))⟩
    rw [context]
    unfold Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.strip
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    exact ⟨column,List.mem_finRange _,List.mem_cons_of_mem _ List.mem_cons_self⟩

theorem take_length_add_append {α : Type} (pre post : List α) (n : Nat) :
    (pre++post).take (pre.length+n)=pre++post.take n := by
  induction pre with
  | nil => simp
  | cons x pre ih =>
    simpa only [List.cons_append,List.length_cons,Nat.succ_add,List.take_succ_cons] using
      congrArg (List.cons x) ih

theorem native_prefix_blocked (r : Occurrence) (native : List StringMove)
    (source : r.source.moves r.frame.turn=framed r.frame.turn native)
    (q : Position 3) (member : q ∈ (native.take r.index.val).map Prod.fst) :
    r.frame.place q ∈ (AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp member
  apply prefix_blocked r (m.1,plainTile r.frame.turn m.2)
  generalize r.index.val=k at *
  rw [source,framed,←List.map_take]
  exact List.mem_map_of_mem hm

/-- A local source certificate sees only the portion before this exact
index, including completed earlier station blocks and the current prefix. -/
theorem segment_prefix_blocked (r : Occurrence) (native : List StringMove)
    (source : r.source.moves r.frame.turn=framed r.frame.turn native)
    (pre segment post : List StringMove) (j : Nat)
    (shape : native=pre++segment++post) (index : r.index.val=pre.length+j)
    (bound : j ≤ segment.length) (q : Position 3)
    (member : q ∈ (pre++segment.take j).map Prod.fst) :
    r.frame.place q ∈ (AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
  apply native_prefix_blocked r native source q
  rw [shape,index,List.append_assoc,take_length_add_append,
    List.take_append_of_le_length bound]
  exact member

/-- A completed prefix of the original source belongs to its strict cut.
The source index, rather than a future pass schedule, supplies completion. -/
theorem completed_prefix_blocked (r : Occurrence) (native pre rest : List StringMove)
    (source : r.source.moves r.frame.turn=framed r.frame.turn native)
    (shape : native=pre++rest) (done : pre.length≤r.index.val)
    (q : Position 3) (member : q∈pre.map Prod.fst) :
    r.frame.place q∈(AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
  apply native_prefix_blocked r native source q
  rw [shape,show r.index.val=pre.length+(r.index.val-pre.length) by omega,
    take_length_add_append,List.map_append,List.mem_append]
  exact Or.inl member

/-- Every noninitial local predecessor is an actual earlier source move.
At local zero the parent witness is supplied by the preceding original block. -/
theorem segment_previous_blocked (r : Occurrence) (native : List StringMove)
    (source : r.source.moves r.frame.turn=framed r.frame.turn native)
    (pre segment post : List StringMove) (j : Nat)
    (shape : native=pre++segment++post) (index : r.index.val=pre.length+j)
    (bound : j < segment.length) (pred : Position 3)
    (initial : r.frame.place pred ∈ (AuthSource.outgoing r : AuthSource code hcode hseed).Blk) :
    r.frame.place (Tile.Construction.Passes.Tdm.RouteRegistration.previous pred segment j) ∈
      (AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
  cases j with
  | zero => exact initial
  | succ k =>
    have hk : k < segment.length := by omega
    rw [Tile.Construction.Passes.Tdm.RouteRegistration.previous,List.getElem?_eq_getElem hk]
    simp only [Option.map_some,Option.getD_some]
    apply segment_prefix_blocked r native source pre segment post (k+1) shape index
      (by omega) (segment[k]).1
    apply List.mem_map.mpr
    refine ⟨segment[k],List.mem_append_right _ ?_,rfl⟩
    exact List.mem_take_iff_getElem.mpr ⟨k,by omega,rfl⟩

theorem copy_parent_blocked (r : Occurrence) (word : WordVersion)
    (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (pass : Fin 2) (mode : Bool)
        (native : List StringMove)
    (source : r.source.moves r.frame.turn=framed r.frame.turn native)
    (bit : Bool) (k : Nat) (pre post : List StringMove) (j : Nat)
    (shape : native=pre++
      (Tile.Construction.Passes.Lift.Lift1J.liftDriver (Tile.Construction.Passes.Lift.Lift1J.relabel
          (Tile.Construction.Passes.Lift.Lift1J.spellG2 pass mode)) p
        (Tile.Construction.Passes.Out.BtermLiftJ.P (32*((word.bits.length:Int)-1),0,0))).placed
        Tile.Construction.Passes.Lift.CopyFamily.identityState bit k++post)
    (index : r.index.val=pre.length+j)
    (bound : j<((Tile.Construction.Passes.Lift.Lift1J.liftDriver
        (Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Passes.Lift.Lift1J.spellG2
        pass mode)) p
      (Tile.Construction.Passes.Out.BtermLiftJ.P (32*((word.bits.length:Int)-1),0,0))).placed
      Tile.Construction.Passes.Lift.CopyFamily.identityState bit k).length)
    (old : (pre=[] ∧ k+1=word.bits.length) ∨
      ∃ oldState oldBit,∀ m∈(Tile.Construction.Passes.Lift.Lift1J.liftDriver
          (Tile.Construction.Passes.Lift.Lift1J.relabel
          (Tile.Construction.Passes.Lift.Lift1J.spellG2 pass mode)) p
        (Tile.Construction.Passes.Out.BtermLiftJ.P (32*((word.bits.length:Int)-1),0,0))).placed
            oldState oldBit (k+1),m∈pre) :
    let v:=Tile.Construction.Passes.Out.BtermLiftJ.P (32*((word.bits.length:Int)-1),0,0)
    let D:=Tile.Construction.Passes.Lift.Lift1J.liftDriver
        (Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Passes.Lift.Lift1J.spellG2
        pass mode)) p v
    r.frame.place (Position.translate (D.origin k)
      (Position.translate v (Tile.Construction.Passes.Out.BtermLiftJ.P
          Tile.Construction.Passes.Lift.Lift1J.parentC)))∈
      (AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
  let v:=Tile.Construction.Passes.Out.BtermLiftJ.P (32*((word.bits.length:Int)-1),0,0)
  let D:=Tile.Construction.Passes.Lift.Lift1J.liftDriver
      (Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Passes.Lift.Lift1J.spellG2
      pass mode)) p v
  change r.frame.place (Position.translate (D.origin k)
    (Position.translate v (Tile.Construction.Passes.Out.BtermLiftJ.P
        Tile.Construction.Passes.Lift.Lift1J.parentC)))∈_
  rcases old with ⟨empty,length⟩ | ⟨oldState,oldBit,member⟩
  · rw [driver_origin_eq (Tile.Construction.Passes.Lift.Lift1J.relabel
      (Tile.Construction.Passes.Lift.Lift1J.spellG2 pass mode))
      (Tile.Construction.Passes.Lift.Lift1J.relabel Tile.Construction.Passes.Lift.Lift1J.spellG) p v
          k,
      initial_parent_position word.bits.length k length p]
    exact parent_strip_blocked r
  · obtain ⟨m,hm,cell⟩ :=copy_parent_member p pass mode v oldState oldBit k
    rw [←cell]
    apply segment_prefix_blocked r native source pre
      (D.placed Tile.Construction.Passes.Lift.CopyFamily.identityState bit k) post j shape index
          bound.le m.1
    exact List.mem_map.mpr ⟨m,List.mem_append_left _ (member m hm),rfl⟩

/-- A checked native step is used at the actual raw birth, after its
source-specific predecessor and literal blockers have been established. -/
theorem local_step_node {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (frame : NativeFrame) (anchor : PhysicalTile 3 String)
    (member : anchor ∈ (simulator code hcode hseed).tileSet)
    (B : Finset (Position 3)) (pred : Position 3) (current next : StringMove)
    (move : (r.position,r.tile)=(frame.place current.1,current.2))
    (prior : frame.place pred ∈ (AuthSource.outgoing r : AuthSource code hcode hseed).Blk)
    (blocked : ∀ q ∈ B,frame.place q ∈ (AuthSource.outgoing r : AuthSource code hcode hseed).Blk)
    (good : Tile.Construction.Passes.Out.BtermLiftJ.GoodStep
      (Coordinates.system (simulator code hcode hseed) frame.turn anchor member) B pred
      (current.1,Coordinates.pull frame.turn current.2)
      (next.1,Coordinates.pull frame.turn next.2)) :
    ((history.placement c).position,(history.placement c).tile)=
      (frame.place next.1,next.2) := by
  apply good_node T c hc a ha parent r registered (B.image frame.place)
    (frame.place pred) (frame.place next.1,next.2) prior
  · intro q hq
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hq
    exact blocked v hv
  · rw [move]
    exact Coordinates.step_to_world _ frame anchor member B pred current next good

/-- The suffix-indexed driver offset equals the actual source column.
The prefix is obtained from original stations membership. -/
theorem lift_column_position (n k column : Nat) (length : n=column+1+k)
    (p : Tile.Construction.Passes.Lift.Lift1J.Parity) :
    let v:=Tile.Construction.Passes.Out.BtermLiftJ.P (32*((n:Int)-1),0,0)
    let D:=Tile.Construction.Passes.Lift.Lift1J.liftDriver
        (Tile.Construction.Passes.Lift.Lift1J.relabel Tile.Construction.Passes.Lift.Lift1J.spellG) p
        v
    Position.translate (D.origin k) v=columnOrigin n column := by
  have bound : column<n := by omega
  rw [Tile.Construction.Dispatch.Cube.columnOrigin_coords n column bound]
  have cast : (n:Int)=(column:Int)+1+(k:Int) := by exact_mod_cast length
  funext axis
  simp only [Position.translate_apply,Tile.Construction.Passes.Driver.Driver.origin_apply]
  fin_cases axis <;>
    simp [Tile.Construction.Passes.Lift.Lift1J.liftDriver,Tile.Construction.Passes.Out.BtermLiftJ.P,
        pos,cast] <;> ring

/-- Reading a station at a retained prefix gives its original word bit,
column and final/nonfinal guard flag. No state or word is guessed. -/
theorem lift_station_guards (r : Occurrence) (word : WordVersion)
    (context : r.source.context.word=word) (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
    (beforeBits suffix : List Bool) (bit : Bool) (wordShape : word.bits=beforeBits++bit::suffix)
    (q : Position 3) (member : q ∈ Tile.Construction.Passes.Lift.Lift1J.guardSet bit
        (decide (suffix=[]))) :
    let v:=Tile.Construction.Passes.Out.BtermLiftJ.P (32*((word.bits.length:Int)-1),0,0)
    let D:=Tile.Construction.Passes.Lift.Lift1J.liftDriver
        (Tile.Construction.Passes.Lift.Lift1J.relabel Tile.Construction.Passes.Lift.Lift1J.spellG) p
        v
    r.frame.place (Position.translate (D.origin suffix.length)
      (Position.translate v q)) ∈
      (AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
  have length : word.bits.length=beforeBits.length+1+suffix.length := by
    simp only [wordShape,List.length_append,List.length_cons]
    omega
  have bound : beforeBits.length<word.bits.length := by omega
  have bitAt : word.bits.get ⟨beforeBits.length,bound⟩=bit := by
    have lookup : word.bits[beforeBits.length]?=some bit := by
      rw [wordShape,List.getElem?_append_right (by omega)]
      simp only [Nat.sub_self,List.getElem?_cons_zero]
    exact Option.some.inj ((List.getElem?_eq_getElem bound).symm.trans lookup)
  have final : decide (suffix=[])=decide (beforeBits.length+1=word.bits.length) := by
    congr 1
    apply propext
    constructor
    · intro empty; subst suffix; simp only [List.length_nil] at length; omega
    · intro last
      apply List.length_eq_zero_iff.mp
      omega
  have occupied:=guards_blocked (code:=code) (hcode:=hcode) (hseed:=hseed) r word context
      ⟨beforeBits.length,bound⟩ q
    (by simpa only [bitAt,←final] using member)
  have offset:=lift_column_position word.bits.length suffix.length beforeBits.length length p
  change r.frame.place (Position.translate
    ((Tile.Construction.Passes.Lift.Lift1J.liftDriver (Tile.Construction.Passes.Lift.Lift1J.relabel
        Tile.Construction.Passes.Lift.Lift1J.spellG) p
      (Tile.Construction.Passes.Out.BtermLiftJ.P (32*((word.bits.length:Int)-1),0,0))).origin
          suffix.length)
    (Position.translate (Tile.Construction.Passes.Out.BtermLiftJ.P
        (32*((word.bits.length:Int)-1),0,0)) q)) ∈ _
  rw [Position.translate_translate]
  change r.frame.place (Position.translate
    (Position.translate
      ((Tile.Construction.Passes.Lift.Lift1J.liftDriver
          (Tile.Construction.Passes.Lift.Lift1J.relabel Tile.Construction.Passes.Lift.Lift1J.spellG)
          p
        (Tile.Construction.Passes.Out.BtermLiftJ.P (32*((word.bits.length:Int)-1),0,0))).origin
            suffix.length)
      (Tile.Construction.Passes.Out.BtermLiftJ.P (32*((word.bits.length:Int)-1),0,0))) q) ∈ _
  rw [offset]
  exact occupied

theorem previous_map (phi : Position 3 → Position 3)
    (psi : PhysicalTile 3 String → PhysicalTile 3 String)
    (pred : Position 3) (xs : List StringMove) (j : Nat) :
    Tile.Construction.Passes.Tdm.RouteRegistration.previous (phi pred)
      (xs.map (fun m => (phi m.1,psi m.2))) j=
      phi (Tile.Construction.Passes.Tdm.RouteRegistration.previous pred xs j) := by
  cases j with
  | zero => rfl
  | succ k =>
    simp only [Tile.Construction.Passes.Tdm.RouteRegistration.previous,List.getElem?_map]
    cases value : xs[k]? <;> rfl

theorem previous_append (pred : Position 3) (xs ys : List StringMove)
    (j : Nat) (bound : j≤xs.length) :
    Tile.Construction.Passes.Tdm.RouteRegistration.previous pred (xs++ys) j=
      Tile.Construction.Passes.Tdm.RouteRegistration.previous pred xs j := by
  cases j with
  | zero => rfl
  | succ k =>
    simp only [Tile.Construction.Passes.Tdm.RouteRegistration.previous,
      List.getElem?_append_left (show k<xs.length by omega)]

/-- Recover the actual source move at a particular original segment index.
This uses the original source list, without changing its Fin witness. -/
theorem source_segment_current (r : Occurrence) (native : List StringMove)
    (source : r.source.moves r.frame.turn=framed r.frame.turn native)
    (pre segment post : List StringMove) (j : Nat)
    (shape : native=pre++segment++post) (index : r.index.val=pre.length+j)
    (bound : j<segment.length) :
    r.localMove=((segment[j]'bound).1,plainTile r.frame.turn (segment[j]'bound).2) := by
  have actual : (r.source.moves r.frame.turn)[r.index.val]?=some r.localMove :=
    List.getElem?_eq_getElem r.index.isLt
  have lookup : (r.source.moves r.frame.turn)[r.index.val]?=
      some ((segment[j]'bound).1,plainTile r.frame.turn (segment[j]'bound).2) := by
    rw [index,source,framed,List.getElem?_map,shape,List.append_assoc,
      List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_append_left bound,List.getElem?_eq_getElem bound]
    rfl
  exact Option.some.inj (actual.symm.trans lookup)

/-- Construct the actual first COPY occurrence from its source word. The
complete LU and its outer frame are retained, with no chosen source alias. -/
theorem copy_first (before : Occurrence) (word : WordVersion)
    (p : Tile.Construction.Passes.Delay.Control.Parity) (pass : Fin 2) (mu : Bool)
    (frame : NativeFrame) (ref : EntryRef) (nonempty : word.bits≠[]) :
    ∃ after : Occurrence, after.source=.copy word p pass mu ∧ after.frame=frame ∧
      after.index.val=0 ∧ after.ref=ref ∧ after.parent=before.ref ∧ after.choice=none ∧
      after.localMove=(Tile.Construction.Passes.Out.BtermLiftJ.P (-1,1,1),plainTile frame.turn
        (Tile.Construction.Passes.Lift.PaintLiftPass.copyLU p pass mu)) := by
  let piece:=SourcePiece.copy word p pass mu
  have head : (piece.moves frame.turn).head?=some
      (Tile.Construction.Passes.Out.BtermLiftJ.P (-1,1,1),plainTile frame.turn
        (Tile.Construction.Passes.Lift.PaintLiftPass.copyLU p pass mu)) := by
    obtain ⟨b,bits,wordBits⟩ := List.exists_cons_of_ne_nil nonempty
    simp only [piece,SourcePiece.moves,List.head?_map,wordBits,
      Tile.Construction.Passes.Lift.PaintLiftCopy.copy_pass_head,Option.map_some]
  have positive : 0 < (piece.moves frame.turn).length := by
    cases shape : piece.moves frame.turn with
    | nil => rw [shape] at head; cases head
    | cons x xs => simp
  let after : Occurrence:=⟨ref,before.ref,piece,frame,by trivial,nonempty,
    ⟨0,positive⟩,none,rfl⟩
  refine ⟨after,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  change (piece.moves frame.turn)[0]'positive=_
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem positive] at head
  exact Option.some.inj head

/-- The literal first TRAVEL station of COPY1's target. Its input word,
mode, parity and full reader are fixed by the original handoff. -/
theorem travel_first (before : Occurrence) (word : WordVersion)
    (p : Tile.Construction.Passes.Delay.Control.Parity) (mu : Tile.Construction.Travel.TrvKey.Mode)
    (frame : NativeFrame) (ref : EntryRef) (nonempty : word.bits≠[]) :
    ∃ after : Occurrence, after.source.context=⟨word,.travel p mu⟩ ∧ after.frame=frame ∧
      after.index.val=0 ∧ after.ref=ref ∧ after.parent=before.ref ∧ after.choice=none ∧
      after.localMove=(pos (-1) 1 1,plainTile frame.turn
        (Tile.Construction.Travel.TrvReader.readerTile p
            (Tile.Construction.Travel.TrvControl.initial mu) false .lu)) ∧
      after.source.producer=pos (-1) 1 0 := by
  have length : 0 < word.bits.length:=List.length_pos_of_ne_nil nonempty
  let column : Fin word.bits.length:=⟨0,length⟩
  let piece:=SourcePiece.travelStation word p mu column
  have origin : columnOrigin word.bits.length 0=pos 0 0 0 := by
    simpa [pos] using Tile.Construction.Dispatch.Cube.columnOrigin_coords word.bits.length 0 length
  have head : (piece.moves frame.turn).head?=some
      (pos (-1) 1 1,plainTile frame.turn
        (Tile.Construction.Travel.TrvReader.readerTile p
            (Tile.Construction.Travel.TrvControl.initial mu) false .lu)) := by
    simp only [piece,SourcePiece.moves,shiftMoves,List.head?_map,
      Tile.Construction.Arm.Parents.Travel.station_head,Option.map_some]
    change some (Position.translate (columnOrigin word.bits.length 0) (pos (-1) 1 1),
      plainTile frame.turn (Tile.Construction.Travel.TrvReader.readerTile p
        (Engine.stateAt (.travel mu) word.bits 0) (word.bits[0]'length) .lu))=_
    rw [origin]
    have zero : pos 0 0 0=(0 : Position 3):=by
      funext axis
      fin_cases axis <;> rfl
    rw [zero]
    simp only [Position.translate,zero_add]
    rfl
  have positive : 0 < (piece.moves frame.turn).length := by
    cases shape : piece.moves frame.turn with
    | nil => rw [shape] at head; cases head
    | cons x xs => simp
  let after : Occurrence:=⟨ref,before.ref,piece,frame,by trivial,nonempty,
    ⟨0,positive⟩,none,rfl⟩
  refine ⟨after,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · change (piece.moves frame.turn)[0]'positive=_
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem positive] at head
    exact Option.some.inj head
  · change Position.translate (columnOrigin word.bits.length 0) (pos (-1) 1 0)=_
    rw [origin]
    funext axis
    fin_cases axis <;> rfl

theorem framed_last_position (r : Occurrence) (native : List StringMove)
    (label : String) (source : r.source.moves r.frame.turn=framed r.frame.turn native)
    (chain : Tile.Construction.Passes.Lift.PaintChain.BondChain
      (native++[(Tile.Construction.Passes.Out.BtermLiftJ.P (-1,18,8),
        fun e => if e=Tile.Checker.TreeStock.zm then some label else none)]))
    (last : r.index.val+1=(r.source.moves r.frame.turn).length) :
    r.localMove.1=Tile.Construction.Passes.Out.BtermLiftJ.P (-1,18,7) := by
  have actual : (r.source.moves r.frame.turn).getLast?=some r.localMove := by
    rw [List.getLast?_eq_getElem?,
      show (r.source.moves r.frame.turn).length-1=r.index.val by omega,
      List.getElem?_eq_getElem r.index.isLt]
    rfl
  rw [source,framed,List.getLast?_map] at actual
  cases original : native.getLast? with
  | none => rw [original,Option.map_none] at actual; cases actual
  | some a =>
    rw [original,Option.map_some,Option.some.injEq] at actual
    rw [←actual]
    exact last_position native label chain a original

theorem copy_last (r : Occurrence) (word : WordVersion)
    (p : Tile.Construction.Passes.Delay.Control.Parity) (pass : Fin 2) (mu : Bool)
    (source : r.source=.copy word p pass mu)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length) :
    r.localMove.1=Tile.Construction.Passes.Out.BtermLiftJ.P (-1,18,7) := by
  have nonempty : word.bits≠[] := by
    have h:=r.nonemptyWord
    simpa only [source,SourcePiece.context] using h
  have chain:=Tile.Construction.Passes.Lift.PaintLiftCopy.copy_pass_chain p pass mu word.bits
      nonempty
  rw [Tile.Construction.Passes.Lift.PaintLiftCopy.copy_lu_spelled] at chain
  exact framed_last_position r (Tile.Construction.Passes.Lift.CopyFamily.shearedPass p pass mu
      word.bits) _
    (by rw [source]; rfl) chain last

/-- Serial advancement uses the existing original choice algorithm. Both
source constructors will derive the zero-choice premise by reduction. -/
theorem serial_target (r : Occurrence) (ref : EntryRef)
    (zero : ∀ i, r.source.choiceReached i=false)
    (next : r.index.val+1 < (r.source.moves r.frame.turn).length) :
    ∃ after : Occurrence, SourceGraph r after ∧ after.ref=ref ∧
      after.parent=r.ref ∧ after.choice=none ∧ after.frame=r.frame ∧
      after.predecessorLocal=r.localMove.1 ∧
      after.localMove=(r.source.moves r.frame.turn)[r.index.val+1] := by
  obtain ⟨after,href,parent,source,frame,index,choice⟩ :=
    Tile.Construction.Head.EvenOutRegistration.serial_child r ref next (by
      intro reached; rw [zero] at reached; cases reached)
  have none : after.choice=none := by
    have zeroAfter : after.source.choiceReached after.index.val=false := by
      generalize after.index.val=k
      rw [source,zero]
    have h:=after.choice_eq
    rw [zeroAfter] at h
    cases chosen : after.choice with
    | none => rfl
    | some old => rw [chosen] at h; cases h
  refine ⟨after,SourceGraph.serial r after source.symm frame.symm index choice,
    href,parent,none,frame,?_,?_⟩
  · simpa only [Occurrence.predecessorLocal,index,source,frame,Nat.add_sub_cancel,
      dif_neg (show ¬r.index.val+1=0 by omega),Occurrence.localMove]
  · simp only [Occurrence.localMove,source,frame,index]

/-- Reify an actual exact-next tuple into the original outgoing graph.
The child is still the complete physical placement in the raw history. -/
theorem serial_node (c : history.NonseedOccurrence) (r : Occurrence)
    (zero : ∀ i, r.source.choiceReached i=false)
    (next : r.index.val+1 < (r.source.moves r.frame.turn).length)
    (out : Direction 3)
    (cell : nbr r.localMove.1 out =
      ((r.source.moves r.frame.turn)[r.index.val+1]'next).1)
    (node : ((history.placement c).position,(history.placement c).tile) =
      (r.frame.place ((r.source.moves r.frame.turn)[r.index.val+1]'next).1,
        ((r.source.moves r.frame.turn)[r.index.val+1]'next).2))
    (positive : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
      (history.placement c).tile (r.frame.direction out)) :
    ∃ after : Occurrence, SourceSuccessor r after ∧
      after.ref=.birth (history.rank c) ∧ after.parent=r.ref ∧ after.choice=none ∧
      ((history.placement c).position,(history.placement c).tile)=
        (after.position,after.tile) := by
  obtain ⟨after,graph,href,parent,none,frame,pred,move⟩ :=
    serial_target r (.birth (history.rank c)) zero next
  have bond : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
      after.tile
      (r.frame.direction out) := by
    change 0 < bondStrength _ _ after.localMove.2 _
    rw [move,←congrArg Prod.snd node]
    exact positive
  refine ⟨after,Tile.Construction.Head.EvenOutRegistration.successor_of_node r after graph parent
    frame pred out ?_ bond,href,parent,none,?_⟩
  · rw [move]
    exact cell
  · rw [node,Occurrence.position,Occurrence.tile,frame,move]

theorem append_head_lookup {α : Type} (xs ys : List α) (h : α)
    (j : Nat) (head : j+1=xs.length → ys.head?=some h) (bound : j<xs.length) :
    (xs++ys)[j+1]?=(xs++[h])[j+1]? := by
  by_cases inside : j+1<xs.length
  · rw [List.getElem?_append_left inside,List.getElem?_append_left inside]
  · have last : j+1=xs.length := by omega
    rw [last,List.getElem?_append_right (by omega),
      List.getElem?_append_right (by omega),Nat.sub_self]
    simpa only [List.head?_eq_getElem?,List.getElem?_cons_zero] using head last

/-- Consume a source-local station check at its exact original global
index. The next item is read from the unchanged full source list. -/
theorem station_serial_node {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (zero : ∀ i,r.source.choiceReached i=false)
    (native pre own tail : List StringMove) (offset : Position 3) (terminal : StringMove)
    (source : r.source.moves r.frame.turn=framed r.frame.turn native)
    (shape : native=pre++own.map (translateMove offset)++tail)
    (j : Nat) (head : j+1=own.length → tail.head?=some (translateMove offset terminal))
    (index : r.index.val=pre.length+j) (bound : j<own.length)
    (B : Finset (Position 3)) (pred : Position 3)
    (initial : r.frame.place (Position.translate offset pred) ∈
      (AuthSource.outgoing r : AuthSource code hcode hseed).Blk)
    (blocked : ∀ q ∈ B,(r.frame.shift offset).place q ∈
      (AuthSource.outgoing r : AuthSource code hcode hseed).Blk)
    (good : ∀ (anchor : PhysicalTile 3 String)
      (member : anchor ∈ (simulator code hcode hseed).tileSet),
      Tile.Construction.Passes.Out.BtermLiftJ.GoodRoute
        (Coordinates.system (simulator code hcode hseed) r.frame.turn anchor member)
        B pred ((own++[terminal]).map (fun m =>
          (m.1,Coordinates.pull r.frame.turn (plainTile r.frame.turn m.2))))) :
    ∃ after : Occurrence, SourceSuccessor r after ∧
      after.ref=.birth (history.rank c) ∧ after.parent=r.ref ∧ after.choice=none ∧
      ((history.placement c).position,(history.placement c).tile)=(after.position,after.tile) := by
  let frame:=r.frame.shift offset
  let xs:=own++[terminal]
  let current:=own[j]'bound
  have nextBound : j+1<xs.length := by simp only [xs,List.length_append,List.length_singleton];omega
  let next:=xs[j+1]'nextBound
  have currentLookup : xs[j]?=some current := by
    rw [List.getElem?_append_left bound,List.getElem?_eq_getElem bound]
  have nextLookup : xs[j+1]?=some next:=List.getElem?_eq_getElem nextBound
  have currentSource:=source_segment_current r native source pre
    (own.map (translateMove offset)) tail j shape index
    (by simpa only [List.length_map] using bound)
  have currentMove : r.localMove=(Position.translate offset current.1,
      plainTile r.frame.turn current.2) := by
    simpa only [List.getElem_map,translateMove,current] using currentSource
  have nextSource : (r.source.moves r.frame.turn)[r.index.val+1]?=
      some (Position.translate offset next.1,plainTile r.frame.turn next.2) := by
    have lookup:=append_head_lookup (own.map (translateMove offset)) tail
      (translateMove offset terminal) j
      (fun last => head (by simpa only [List.length_map] using last))
      (by simpa only [List.length_map] using bound)
    have ext : own.map (translateMove offset)++[translateMove offset terminal]=
        xs.map (translateMove offset) := by
      simp only [xs,List.map_append,List.map_cons,List.map_nil]
    rw [ext,List.getElem?_map,nextLookup,Option.map_some] at lookup
    rw [index,source,framed,List.getElem?_map,shape,List.append_assoc,
      show pre.length+j+1=pre.length+(j+1) by omega,
      List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,lookup]
    rfl
  have serialBound : r.index.val+1<(r.source.moves r.frame.turn).length :=
    (List.getElem?_eq_some_iff.mp nextSource).1
  have nextValue : ((r.source.moves r.frame.turn)[r.index.val+1]'serialBound)=
      (Position.translate offset next.1,plainTile r.frame.turn next.2) :=
    Option.some.inj ((List.getElem?_eq_getElem serialBound).symm.trans nextSource)
  obtain ⟨position,stock,positive,fresh⟩ :=
    Tile.Construction.Select.InteriorLift.birth_contact T c hc a ha parent
  rw [registered] at position positive fresh
  change (history.placement c).position=nbr r.position (raw.parent c).direction.opposite at position
  change 0<bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
      (history.placement c).tile
    (raw.parent c).direction.opposite at positive
  let anchor:=(history.placement c).tile
  have anchorMember : anchor ∈ (simulator code hcode hseed).tileSet := by
    rw [Tile.Construction.Platform.Construction.simulator_stock]
    exact stock
  have localGood:=Tile.Construction.Passes.Tdm.RouteRegistration.good_at _ B pred _
    (good anchor anchorMember) j
    (current.1,Coordinates.pull r.frame.turn (plainTile r.frame.turn current.2))
    (next.1,Coordinates.pull r.frame.turn (plainTile r.frame.turn next.2))
    (by rw [List.getElem?_map,currentLookup];rfl)
    (by rw [List.getElem?_map,nextLookup];rfl)
  have previousPaint:=previous_map (fun q => q)
    (fun t => Coordinates.pull r.frame.turn (plainTile r.frame.turn t)) pred xs j
  rw [previousPaint] at localGood
  have occupied:=segment_previous_blocked (code:=code) (hcode:=hcode) (hseed:=hseed)
    r native source pre (own.map (translateMove offset)) tail j shape index
    (by simpa only [List.length_map] using bound) (Position.translate offset pred) initial
  have previousShift:=previous_map (Position.translate offset) (fun t => t) pred own j
  change Tile.Construction.Passes.Tdm.RouteRegistration.previous (Position.translate offset pred)
    (own.map (translateMove offset)) j=
    Position.translate offset (Tile.Construction.Passes.Tdm.RouteRegistration.previous pred own j)
        at previousShift
  rw [previousShift] at occupied
  have prior : frame.place (Tile.Construction.Passes.Tdm.RouteRegistration.previous pred xs j) ∈
      (AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
    rw [previous_append pred own [terminal] j bound.le]
    rw [Tile.Construction.Tower.PredSeams.frame_shift_place]
    exact occupied
  have currentWorld : (r.position,r.tile)=
      (frame.place current.1,plainTile frame.turn current.2) := by
    change (r.frame.place r.localMove.1,r.localMove.2)=_
    rw [currentMove]
    rw [Tile.Construction.Tower.PredSeams.frame_shift_place]
    rfl
  have node:=local_step_node T c hc a ha parent r registered frame anchor anchorMember B
    (Tile.Construction.Passes.Tdm.RouteRegistration.previous pred xs j)
    (current.1,plainTile frame.turn current.2) (next.1,plainTile frame.turn next.2)
    currentWorld prior blocked localGood
  obtain ⟨out,edge,receivers,other⟩ := localGood
  have nativeEdge : nbr r.localMove.1 out=
      ((r.source.moves r.frame.turn)[r.index.val+1]'serialBound).1 := by
    rw [currentMove,nextValue]
    change nbr (Position.translate offset current.1) out=Position.translate offset next.1
    rw [route_nbr_translate,edge]
  have nativeNode : ((history.placement c).position,(history.placement c).tile)=
      (r.frame.place ((r.source.moves r.frame.turn)[r.index.val+1]'serialBound).1,
        ((r.source.moves r.frame.turn)[r.index.val+1]'serialBound).2) := by
    rw [nextValue]
    rw [Tile.Construction.Tower.PredSeams.frame_shift_place] at node
    exact node
  have nodePosition : (history.placement c).position=
      r.frame.place ((r.source.moves r.frame.turn)[r.index.val+1]'serialBound).1 :=
    congrArg Prod.fst nativeNode
  have direction : (raw.parent c).direction.opposite=r.frame.direction out := by
    apply Tile.Construction.Prefix.StationRoute.nbr_dir_inj (p:=r.position)
    change nbr r.position (raw.parent c).direction.opposite=_
    rw [←position]
    rw [nodePosition]
    change r.frame.place _=nbr (r.frame.place r.localMove.1)
        (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn out)
    rw [Tile.Construction.Return.KeyedReturnContact.place_nbr,nativeEdge]
  apply serial_node c r zero serialBound out nativeEdge nativeNode
  rw [←direction]
  exact positive

/-- Every route blocker is already written: the guide cells occur in
the completed original station prefix, while the stop is inherited. -/
theorem lift_route_blocked (r : Occurrence) (word : WordVersion)
    (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (key :
        Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (live : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
        (Engine.finalState .lift1 word.bits)=some key)
    (source : r.source=.lift1 word p key live)
    (done : (liftStations word p).length≤r.index.val)
    (q : Position 3) (member : q∈Tile.Construction.Passes.Lift.Lift1RouteJ.BR word.bits.length) :
    r.frame.place q ∈ (AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
  have nonempty : word.bits≠[] := by simpa only [source,SourcePiece.context] using r.nonemptyWord
  simp only [Tile.Construction.Passes.Lift.Lift1RouteJ.BR,List.mem_toFinset,List.mem_map] at member
  obtain ⟨point,member,rfl⟩ := member
  simp only [Tile.Construction.Passes.Lift.Lift1RouteJ.blockersR,List.mem_append,List.mem_map,
      List.mem_range,
    List.mem_singleton] at member
  rcases member with ⟨column,bound,rfl⟩ | rfl
  · let v:=Tile.Construction.Passes.Out.BtermLiftJ.P (32*((word.bits.length:Int)-1),0,0)
    let D:=Tile.Construction.Passes.Lift.Lift1J.liftDriver
        (Tile.Construction.Passes.Lift.Lift1J.relabel Tile.Construction.Passes.Lift.Lift1J.spellG) p
        v
    obtain ⟨m,hm,coordinate⟩ := pass_cell_member (Tile.Construction.Passes.Lift.Lift1J.relabel
        Tile.Construction.Passes.Lift.Lift1J.spellG) p v
      (31,8,6) (fun state bit => (Tile.Construction.Passes.Lift.Lift1RouteJ.off_facts p bit
        (Tile.Construction.Passes.Lift.Lft1Control.written state bit)).2) word.bits
            Tile.Construction.Passes.Lift.Lft1Control.initial column bound
    have cell : m.1=Tile.Construction.Passes.Out.BtermLiftJ.P
        (Tile.Construction.Passes.Lift.Lift1RouteJ.guideC column) := by
      rw [coordinate,Position.translate_translate]
      change Position.translate (Position.translate (D.origin (word.bits.length-1-column)) v)
        (Tile.Construction.Passes.Out.BtermLiftJ.P (31,8,6))=_
      rw [lift_column_position word.bits.length (word.bits.length-1-column) column (by omega) p,
        Tile.Construction.Dispatch.Cube.columnOrigin_coords word.bits.length column bound]
      funext axis
      fin_cases axis <;>
        simp [Position.translate,Tile.Construction.Passes.Out.BtermLiftJ.P,
            Tile.Construction.Passes.Lift.Lift1RouteJ.guideC,pos] <;> ring
    apply completed_prefix_blocked r
      (liftStations word p ++ Tile.Construction.Passes.Lift.Lft1Shear.shearMoves
        (Tile.Construction.Passes.Lift.Lft1Route.routePieceN p key word.bits.length))
            (liftStations word p) _
      (by rw [source];exact lift_source word p key live r.frame.turn nonempty) rfl done
    exact List.mem_map.mpr ⟨m,hm,cell⟩
  · apply strip_blocked r ⟨.stop,r.frame.place (pos (-1) 8 4)⟩
    unfold Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.strip
    exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-- The final emitted source move has a complete receiver outside the
source list. It remains the same actual tile of the original stock. -/
theorem terminal_node {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (native pre own : List StringMove) (terminal : StringMove)
    (source : r.source.moves r.frame.turn=framed r.frame.turn native)
    (shape : native=pre++own) (done : pre.length≤r.index.val)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length)
    (B : Finset (Position 3)) (pred : Position 3)
    (initial : r.frame.place pred∈(AuthSource.outgoing r : AuthSource code hcode hseed).Blk)
    (blocked : ∀ q∈B,r.frame.place q∈(AuthSource.outgoing r : AuthSource code hcode hseed).Blk)
    (good : ∀ (anchor : PhysicalTile 3 String)
      (member : anchor∈(simulator code hcode hseed).tileSet),
      Tile.Construction.Passes.Out.BtermLiftJ.GoodRoute
        (Coordinates.system (simulator code hcode hseed) r.frame.turn anchor member) B pred
        ((own++[terminal]).map (fun m =>
          (m.1,Coordinates.pull r.frame.turn (plainTile r.frame.turn m.2))))) :
    ((history.placement c).position,(history.placement c).tile)=
      (r.frame.place terminal.1,plainTile r.frame.turn terminal.2) := by
  let j:=r.index.val-pre.length
  have length : (r.source.moves r.frame.turn).length=pre.length+own.length := by
    rw [source,framed,List.length_map,shape,List.length_append]
  have index : r.index.val=pre.length+j := by omega
  have bound : j<own.length := by omega
  have endIndex : j+1=own.length := by omega
  let current:=own[j]'bound
  let xs:=own++[terminal]
  have currentLookup : xs[j]?=some current := by
    rw [List.getElem?_append_left bound,List.getElem?_eq_getElem bound]
  have nextLookup : xs[j+1]?=some terminal := by
    rw [endIndex,List.getElem?_append_right (by omega),Nat.sub_self,List.getElem?_cons_zero]
  have move:=source_segment_current r native source pre own [] j
    (by rw [List.append_nil];exact shape) index bound
  change r.localMove=(current.1,plainTile r.frame.turn current.2) at move
  have occupied:=segment_previous_blocked (code:=code) (hcode:=hcode) (hseed:=hseed)
    r native source pre own [] j (by rw [List.append_nil];exact shape) index bound pred initial
  have prior : r.frame.place (Tile.Construction.Passes.Tdm.RouteRegistration.previous pred xs j)∈
      (AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
    rw [previous_append pred own [terminal] j bound.le]
    exact occupied
  have anchorMember : (history.placement c).tile∈(simulator code hcode hseed).tileSet := by
    rw [Tile.Construction.Platform.Construction.simulator_stock]
    exact (Tile.Construction.Select.InteriorLift.birth_contact T c hc a ha parent).2.1
  have step:=Tile.Construction.Passes.Tdm.RouteRegistration.good_at _ B pred _
    (good _ anchorMember) j
    (current.1,Coordinates.pull r.frame.turn (plainTile r.frame.turn current.2))
    (terminal.1,Coordinates.pull r.frame.turn (plainTile r.frame.turn terminal.2))
    (by rw [List.getElem?_map,currentLookup];rfl)
    (by rw [List.getElem?_map,nextLookup];rfl)
  rw [previous_map (fun q => q)
    (fun t => Coordinates.pull r.frame.turn (plainTile r.frame.turn t)) pred xs j] at step
  apply local_step_node T c hc a ha parent r registered r.frame _ anchorMember B
    (Tile.Construction.Passes.Tdm.RouteRegistration.previous pred xs j)
    (current.1,plainTile r.frame.turn current.2)
    (terminal.1,plainTile r.frame.turn terminal.2) _ prior blocked step
  change (r.frame.place r.localMove.1,r.localMove.2)=_
  rw [move]

/-- Every station index of both original COPY passes advances in the
same source, retaining its actual bit, pass, mode and full coloured tile. -/
theorem copy_station_node {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (word : WordVersion) (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (pass : Fin 2)
        (mode : Bool)
    (source : r.source=.copy word p pass mode)
    (station : r.index.val<(Tile.Construction.Passes.Lift.PaintLiftCopy.copyStationsAt p pass mode 0
        word.bits).length) :
    ∃ after : Occurrence, SourceSuccessor r after ∧
      after.ref=.birth (history.rank c) ∧ after.parent=r.ref ∧ after.choice=none ∧
      ((history.placement c).position,(history.placement c).tile)=(after.position,after.tile) := by
  have nonempty : word.bits≠[] := by simpa only [source,SourcePiece.context] using r.nonemptyWord
  let v:=Tile.Construction.Passes.Out.BtermLiftJ.P (32*((word.bits.length:Int)-1),0,0)
  let D:=Tile.Construction.Passes.Lift.Lift1J.liftDriver
      (Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Passes.Lift.Lift1J.spellG2
      pass mode)) p v
  let route:=(Tile.Construction.Passes.Lift.Lift1RouteJ.routeR word.bits.length).map
      (Tile.Construction.Passes.Lift.Lift1J.relabelMove
    (Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
        (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p pass mode)))
  let native:=Tile.Construction.Passes.Lift.Lift1J.passMoves D
      Tile.Construction.Passes.Lift.CopyFamily.identityState word.bits++route
  have stationsEq : Tile.Construction.Passes.Lift.PaintLiftCopy.copyStationsAt p pass mode 0
      word.bits=
      Tile.Construction.Passes.Lift.Lift1J.passMoves D
          Tile.Construction.Passes.Lift.CopyFamily.identityState word.bits :=
    copy_stations_driver p pass mode word.bits 0 v (by simp only [Nat.cast_zero,zero_add];rfl)
  have sourceNative : r.source.moves r.frame.turn=framed r.frame.turn native := by
    rw [source]
    have h:=copy_source word p pass mode r.frame.turn nonempty
    rw [stationsEq] at h
    exact h
  obtain ⟨t,member,pre,j,bound,shape,index,old⟩ :=pass_ordinal D word.bits
    Tile.Construction.Passes.Lift.CopyFamily.identityState r.index.val
        (by simpa only [stationsEq] using station)
  rcases t with ⟨state,bit,suffix⟩
  have identity : state=Tile.Construction.Passes.Lift.CopyFamily.identityState :=
    copy_station_identity p pass mode v word.bits (state,bit,suffix) member
  subst state
  obtain ⟨beforeBits,wordShape⟩ :=D.mem_stations
      Tile.Construction.Passes.Lift.CopyFamily.identityState word.bits
    (Tile.Construction.Passes.Lift.CopyFamily.identityState,bit,suffix) member
  let own:=(Tile.Construction.Passes.Lift.Lift1J.ents p bit bit).map
    (fun en => (Tile.Construction.Passes.Out.BtermLiftJ.P en.c,
                Tile.Construction.Passes.Lift.LftCopyGrammar.copyStationTile p pass mode bit en))
  let offset:=Position.translate (D.origin suffix.length) v
  let tail:=Tile.Construction.Passes.Lift.Lift1J.passMoves D
      (D.step Tile.Construction.Passes.Lift.CopyFamily.identityState bit) suffix++route
  have step : D.step Tile.Construction.Passes.Lift.CopyFamily.identityState
      bit=Tile.Construction.Passes.Lift.CopyFamily.identityState :=
    Tile.Construction.Passes.Lift.CopyFamily.identity_step bit
  have placed : D.placed Tile.Construction.Passes.Lift.CopyFamily.identityState bit suffix.length=
      own.map (translateMove offset) :=copy_placed_shape p pass mode v bit suffix.length
  have fullShape : native=pre++own.map (translateMove offset)++tail := by
    change Tile.Construction.Passes.Lift.Lift1J.passMoves D _ _ ++route=_
    rw [shape,placed]
    simp only [tail,List.append_assoc]
  have localBound : j<own.length := by simpa only [placed,List.length_map] using bound
  have oldParent:=copy_parent_blocked (code:=code) (hcode:=hcode) (hseed:=hseed)
    r word p pass mode native sourceNative bit suffix.length pre tail j
    (by
      change native=pre++D.placed Tile.Construction.Passes.Lift.CopyFamily.identityState bit
          suffix.length++tail
      change Tile.Construction.Passes.Lift.Lift1J.passMoves D _ _ ++route=_
      rw [shape]
      simp only [tail,List.append_assoc]) index bound old
  have initial : r.frame.place (Position.translate offset
      (Tile.Construction.Passes.Out.BtermLiftJ.P Tile.Construction.Passes.Lift.Lift1J.parentC))∈
      (AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
    simpa only [offset,D,v,Position.translate,Pi.add_apply,add_assoc] using oldParent
  apply station_serial_node T c hc a ha parent r registered
    (fun i => by rw [source];rfl) native pre own tail offset
    (copyEnd p pass mode (decide (suffix=[]))) sourceNative fullShape j
    (fun _ => by simpa only [tail,offset,D,route,step] using
      copy_following_head p pass mode v suffix word.bits.length rfl)
    index localBound (Tile.Construction.Passes.Lift.Lift1J.guardSet bit (decide (suffix=[])))
    (Tile.Construction.Passes.Out.BtermLiftJ.P Tile.Construction.Passes.Lift.Lift1J.parentC) initial
  · intro q hq
    have h:=lift_station_guards (code:=code) (hcode:=hcode) (hseed:=hseed)
      r word (by rw [source];rfl) p beforeBits suffix bit wordShape q hq
    have origins : D.origin suffix.length=
        (Tile.Construction.Passes.Lift.Lift1J.liftDriver
            (Tile.Construction.Passes.Lift.Lift1J.relabel
            Tile.Construction.Passes.Lift.Lift1J.spellG) p v).origin suffix.length :=
      driver_origin_eq _ _ p v suffix.length
    rw [Tile.Construction.Tower.PredSeams.frame_shift_place]
    change r.frame.place (Position.translate (D.origin suffix.length) v+q)∈_
    rw [origins]
    simpa only [v,Position.translate,Pi.add_apply,add_assoc] using h
  · intro anchor anchorMember
    by_cases final : suffix=[]
    · simpa only [own,final,decide_true,copyEnd,if_true,List.map_append,
        List.map_cons,List.map_nil,List.map_map,Function.comp_def] using
        copy_final_good (simulator code hcode hseed)
          (by rw [Tile.Construction.Platform.Construction.simulator_stock])
              (by rw [Tile.Construction.Platform.Construction.simulator_glue])
          r.frame.turn anchor anchorMember p pass mode bit
    · have notFinal : decide (suffix=[])=false := by simp [final]
      simpa only [own,notFinal,copyEnd,Bool.false_eq_true,if_false,List.map_append,
        List.map_cons,List.map_nil,List.map_map,Function.comp_def] using
        copy_nonfinal_good (simulator code hcode hseed)
          (by rw [Tile.Construction.Platform.Construction.simulator_stock])
              (by rw [Tile.Construction.Platform.Construction.simulator_glue])
          r.frame.turn anchor anchorMember p pass mode bit

/-- Every route blocker is already written: the guide cells occur in
the completed original station prefix, while the stop is inherited. -/
theorem copy_route_blocked (r : Occurrence) (word : WordVersion)
    (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (pass : Fin 2) (mode : Bool)
    (source : r.source=.copy word p pass mode)
    (done : (Tile.Construction.Passes.Lift.PaintLiftCopy.copyStationsAt p pass mode 0
        word.bits).length≤r.index.val)
    (q : Position 3) (member : q∈Tile.Construction.Passes.Lift.Lift1RouteJ.BR word.bits.length) :
    r.frame.place q ∈ (AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
  have nonempty : word.bits≠[] := by simpa only [source,SourcePiece.context] using r.nonemptyWord
  simp only [Tile.Construction.Passes.Lift.Lift1RouteJ.BR,List.mem_toFinset,List.mem_map] at member
  obtain ⟨point,member,rfl⟩ := member
  simp only [Tile.Construction.Passes.Lift.Lift1RouteJ.blockersR,List.mem_append,List.mem_map,
      List.mem_range,
    List.mem_singleton] at member
  rcases member with ⟨column,bound,rfl⟩ | rfl
  · let v:=Tile.Construction.Passes.Out.BtermLiftJ.P (32*((word.bits.length:Int)-1),0,0)
    let D:=Tile.Construction.Passes.Lift.Lift1J.liftDriver
        (Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Passes.Lift.Lift1J.spellG2
        pass mode)) p v
    obtain ⟨m,hm,coordinate⟩ := pass_cell_member (Tile.Construction.Passes.Lift.Lift1J.relabel
        (Tile.Construction.Passes.Lift.Lift1J.spellG2 pass mode)) p v
      (31,8,6) (fun state bit => (Tile.Construction.Passes.Lift.Lift1RouteJ.off_facts p bit
        (Tile.Construction.Passes.Lift.Lft1Control.written state bit)).2) word.bits
            Tile.Construction.Passes.Lift.CopyFamily.identityState column bound
    have cell : m.1=Tile.Construction.Passes.Out.BtermLiftJ.P
        (Tile.Construction.Passes.Lift.Lift1RouteJ.guideC column) := by
      rw [coordinate,Position.translate_translate]
      change Position.translate (Position.translate (D.origin (word.bits.length-1-column)) v)
        (Tile.Construction.Passes.Out.BtermLiftJ.P (31,8,6))=_
      rw [driver_origin_eq _ (Tile.Construction.Passes.Lift.Lift1J.relabel
          Tile.Construction.Passes.Lift.Lift1J.spellG) p v]
      rw [lift_column_position word.bits.length (word.bits.length-1-column) column (by omega) p,
        Tile.Construction.Dispatch.Cube.columnOrigin_coords word.bits.length column bound]
      funext axis
      fin_cases axis <;>
        simp [Position.translate,Tile.Construction.Passes.Out.BtermLiftJ.P,
            Tile.Construction.Passes.Lift.Lift1RouteJ.guideC,pos] <;> ring
    apply completed_prefix_blocked r
      ((Tile.Construction.Passes.Lift.PaintLiftCopy.copyStationsAt p pass mode 0 word.bits) ++
          (Tile.Construction.Passes.Lift.Lift1RouteJ.routeR word.bits.length).map
          (Tile.Construction.Passes.Lift.Lift1J.relabelMove
        (Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
            (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p pass mode))))
            (Tile.Construction.Passes.Lift.PaintLiftCopy.copyStationsAt p pass mode 0 word.bits) _
      (by rw [source];exact copy_source word p pass mode r.frame.turn nonempty) rfl done
    have stationsEq:=copy_stations_driver p pass mode word.bits 0 v
      (by simp only [Nat.cast_zero,zero_add];rfl)
    exact List.mem_map.mpr ⟨m,by rw [stationsEq];exact hm,cell⟩
  · apply strip_blocked r ⟨.stop,r.frame.place (pos (-1) 8 4)⟩
    unfold Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.strip
    exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-- The route's first predecessor is the actual final station fork, which
is strictly before every route ordinal in the unchanged source list. -/
theorem copy_route_parent (r : Occurrence) (word : WordVersion)
    (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (pass : Fin 2) (mode : Bool)
    (source : r.source=.copy word p pass mode)
    (done : (Tile.Construction.Passes.Lift.PaintLiftCopy.copyStationsAt p pass mode 0
        word.bits).length≤r.index.val) :
    r.frame.place (Tile.Construction.Passes.Out.BtermLiftJ.P
        ((31,1,0)+Tile.Construction.Passes.Lift.Lift1RouteJ.sh32 ((word.bits.length:Int)-1))) ∈
      (AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
  have nonempty : word.bits≠[] := by simpa only [source,SourcePiece.context] using r.nonemptyWord
  have positive : 0<word.bits.length:=List.length_pos_of_ne_nil nonempty
  let v:=Tile.Construction.Passes.Out.BtermLiftJ.P (32*((word.bits.length:Int)-1),0,0)
  let D:=Tile.Construction.Passes.Lift.Lift1J.liftDriver
      (Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Passes.Lift.Lift1J.spellG2
      pass mode)) p v
  have present : ∀ (state : Tile.Construction.Passes.Lift.Lft1Control.State) (bit : Bool),
      ∃ en ∈ Tile.Construction.Passes.Lift.Lift1J.ents p bit
          (Tile.Construction.Passes.Lift.Lft1Control.written state bit),en.c=(31,1,0) := by
    intro state bit
    obtain ⟨en,last,coordinate⟩ := (Tile.Construction.Passes.Lift.Lift1J.allShapes p bit
        (Tile.Construction.Passes.Lift.Lft1Control.written state bit)).last
    exact ⟨en,List.mem_of_getLast? last,coordinate⟩
  obtain ⟨m,hm,coordinate⟩ := pass_cell_member (Tile.Construction.Passes.Lift.Lift1J.relabel
      (Tile.Construction.Passes.Lift.Lift1J.spellG2 pass mode)) p v
    (31,1,0) present word.bits Tile.Construction.Passes.Lift.CopyFamily.identityState
        (word.bits.length-1) (by omega)
  have cell : m.1=Tile.Construction.Passes.Out.BtermLiftJ.P
      ((31,1,0)+Tile.Construction.Passes.Lift.Lift1RouteJ.sh32 ((word.bits.length:Int)-1)) := by
    rw [coordinate,Nat.sub_self,Tile.Construction.Passes.Driver.Driver.origin_zero]
    funext axis
    fin_cases axis <;>
      simp [v,Position.translate,Tile.Construction.Passes.Out.BtermLiftJ.P,
          Tile.Construction.Passes.Lift.Lift1RouteJ.sh32] <;> ring
  apply completed_prefix_blocked r
    ((Tile.Construction.Passes.Lift.PaintLiftCopy.copyStationsAt p pass mode 0 word.bits) ++
        (Tile.Construction.Passes.Lift.Lift1RouteJ.routeR word.bits.length).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove
      (Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
          (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p pass mode))))
          (Tile.Construction.Passes.Lift.PaintLiftCopy.copyStationsAt p pass mode 0 word.bits) _
    (by rw [source];exact copy_source word p pass mode r.frame.turn nonempty) rfl done
  have stationsEq:=copy_stations_driver p pass mode word.bits 0 v
    (by simp only [Nat.cast_zero,zero_add];rfl)
  exact List.mem_map.mpr ⟨m,by rw [stationsEq];exact hm,cell⟩

/-- Nonterminal route indices advance in the original COPY source.
Every guide and the route predecessor are already in its actual cut. -/
theorem copy_route_serial_node {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (word : WordVersion) (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (pass : Fin 2)
        (mode : Bool)
    (source : r.source=.copy word p pass mode)
    (done : (Tile.Construction.Passes.Lift.PaintLiftCopy.copyStationsAt p pass mode 0
        word.bits).length≤r.index.val)
    (more : r.index.val+1<(r.source.moves r.frame.turn).length) :
    ∃ after : Occurrence, SourceSuccessor r after ∧
      after.ref=.birth (history.rank c) ∧ after.parent=r.ref ∧ after.choice=none ∧
      ((history.placement c).position,(history.placement c).tile)=(after.position,after.tile) := by
  have nonempty : word.bits≠[] := by simpa only [source,SourcePiece.context] using r.nonemptyWord
  let own:=(Tile.Construction.Passes.Lift.Lift1RouteJ.routeR word.bits.length).map
      (Tile.Construction.Passes.Lift.Lift1J.relabelMove
    (Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
        (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p pass mode)))
  let native:=Tile.Construction.Passes.Lift.PaintLiftCopy.copyStationsAt p pass mode 0
      word.bits++own
  let j:=r.index.val-(Tile.Construction.Passes.Lift.PaintLiftCopy.copyStationsAt p pass mode 0
      word.bits).length
  have sourceNative : r.source.moves r.frame.turn=framed r.frame.turn native := by
    rw [source]
    exact copy_source word p pass mode r.frame.turn nonempty
  have length :
      (r.source.moves
      r.frame.turn).length=(Tile.Construction.Passes.Lift.PaintLiftCopy.copyStationsAt p pass mode 0
      word.bits).length+own.length := by
    rw [sourceNative,framed,List.length_map,List.length_append]
  have index : r.index.val=(Tile.Construction.Passes.Lift.PaintLiftCopy.copyStationsAt p pass mode 0
      word.bits).length+j := by omega
  have bound : j<own.length := by have h:=r.index.isLt;omega
  have next : j+1<own.length := by omega
  have noShift : own.map (translateMove (0 : Position 3))=own := by
    calc
      own.map (translateMove (0 : Position 3))=own.map id := by
        apply List.map_congr_left
        intro m member
        exact Prod.ext (Tile.Construction.Passes.Driver.translate_zero m.1) rfl
      _ = own := List.map_id own
  apply station_serial_node T c hc a ha parent r registered
    (fun i => by rw [source];rfl) native (Tile.Construction.Passes.Lift.PaintLiftCopy.copyStationsAt
        p pass mode 0 word.bits) own [] 0
    (Tile.Construction.Passes.Out.BtermLiftJ.P (-1,18,8),copyTerminal p pass mode)
    sourceNative (by rw [noShift,List.append_nil]) j (fun last => by omega) index bound
    (Tile.Construction.Passes.Lift.Lift1RouteJ.BR word.bits.length)
    (Tile.Construction.Passes.Out.BtermLiftJ.P ((31,1,
        0)+Tile.Construction.Passes.Lift.Lift1RouteJ.sh32 ((word.bits.length:Int)-1)))
  · simpa only [Tile.Construction.Passes.Driver.translate_zero] using
      copy_route_parent (code:=code) (hcode:=hcode) (hseed:=hseed) r word p pass mode source done
  · intro q hq
    rw [Tile.Construction.Tower.PredSeams.frame_shift_place,zero_add]
    exact copy_route_blocked r word p pass mode source done q hq
  · intro anchor member
    simpa only [List.map_append,List.map_cons,List.map_nil] using
      copy_route_good (simulator code hcode hseed)
        (by rw [Tile.Construction.Platform.Construction.simulator_stock])
        (by rw [Tile.Construction.Platform.Construction.simulator_glue]) r.frame.turn anchor member
            p pass mode word.bits.length
        (List.length_pos_of_ne_nil nonempty)

/-- The last COPY move hands its actual output to COPY1 or TRAVEL. The
complete child LU and its frame, reference and choice are preserved. -/
theorem copy_terminal_node {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (word : WordVersion) (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (pass : Fin 2)
        (mode : Bool)
    (source : r.source=.copy word p pass mode)
    (done : (Tile.Construction.Passes.Lift.PaintLiftCopy.copyStationsAt p pass mode 0
        word.bits).length≤r.index.val)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length) :
    ∃ after : Occurrence, SourceSuccessor r after ∧
      after.ref=.birth (history.rank c) ∧ after.parent=r.ref ∧ after.choice=none ∧
      ((history.placement c).position,(history.placement c).tile)=(after.position,after.tile) := by
  have nonempty : word.bits≠[] := by simpa only [source,SourcePiece.context] using r.nonemptyWord
  let own:=(Tile.Construction.Passes.Lift.Lift1RouteJ.routeR word.bits.length).map
      (Tile.Construction.Passes.Lift.Lift1J.relabelMove
    (Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
        (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p pass mode)))
  let native:=Tile.Construction.Passes.Lift.PaintLiftCopy.copyStationsAt p pass mode 0
      word.bits++own
  let endTile:=copyTerminal p pass mode
  have node : ((history.placement c).position,(history.placement c).tile)=
      (r.frame.place (Tile.Construction.Passes.Out.BtermLiftJ.P (-1,18,8)),
          plainTile r.frame.turn endTile) := by
    apply terminal_node T c hc a ha parent r registered native
        (Tile.Construction.Passes.Lift.PaintLiftCopy.copyStationsAt p pass mode 0 word.bits) own
      (Tile.Construction.Passes.Out.BtermLiftJ.P (-1,18,8),endTile)
      (by rw [source];exact copy_source word p pass mode r.frame.turn nonempty) rfl done last
      (Tile.Construction.Passes.Lift.Lift1RouteJ.BR word.bits.length)
      (Tile.Construction.Passes.Out.BtermLiftJ.P ((31,1,
          0)+Tile.Construction.Passes.Lift.Lift1RouteJ.sh32 ((word.bits.length:Int)-1)))
      (copy_route_parent r word p pass mode source done)
      (copy_route_blocked r word p pass mode source done)
    intro anchor member
    simpa only [List.map_append,List.map_cons,List.map_nil] using
      copy_route_good (simulator code hcode hseed)
        (by rw [Tile.Construction.Platform.Construction.simulator_stock])
        (by rw [Tile.Construction.Platform.Construction.simulator_glue]) r.frame.turn anchor member
            p pass mode word.bits.length
        (List.length_pos_of_ne_nil nonempty)
  let nextWord:=word.write r.source.output
  have nextNonempty : nextWord.bits≠[] := by
    have length:=Tile.Construction.Passes.Delay.Generation.output_length (Engine.copy pass)
        word.bits
    intro empty
    change r.source.output=[] at empty
    rw [source] at empty
    change Engine.output (.copy pass) word.bits=[] at empty
    rw [empty] at length
    simp only [List.length_nil] at length
    have positive:=List.length_pos_of_ne_nil nonempty
    omega
  have firstTarget : ∃ after : Occurrence, SourceGraph r after ∧
      after.frame=r.frame.shift (pos 0 17 7) ∧ after.index.val=0 ∧
      after.ref=.birth (history.rank c) ∧ after.parent=r.ref ∧ after.choice=none ∧
      after.localMove=(Tile.Construction.Passes.Out.BtermLiftJ.P (-1,1,1),
          plainTile r.frame.turn endTile) ∧
      after.source.producer=pos (-1) 1 0 := by
    by_cases zero : pass.val=0
    · have passZero : pass=0:=Fin.ext zero
      subst pass
      obtain ⟨after,afterSource,afterFrame,first,ref,parentRef,none,move⟩ :=
        copy_first r nextWord p.flip 1 mode (r.frame.shift (pos 0 17 7))
          (.birth (history.rank c)) nextNonempty
      have graph : SourceGraph r after := by
        apply SourceGraph.handoff r after _ last first none
        rw [source,afterSource,afterFrame]
        dsimp only [nextWord]
        rw [source]
        rfl
      refine ⟨after,graph,afterFrame,first,ref,parentRef,none,?_,?_⟩
      · simpa only [afterFrame,NativeFrame.shift,endTile,copyTerminal,Fin.val_zero,ite_true] using
          move
      · rw [afterSource];rfl
    · have passOne : pass=1:=Fin.ext (by omega)
      subst pass
      obtain ⟨after,context,afterFrame,first,ref,parentRef,none,move,producer⟩ :=
        travel_first r nextWord p.flip (if mode then .T else .D)
          (r.frame.shift (pos 0 17 7)) (.birth (history.rank c)) nextNonempty
      have graph : SourceGraph r after := by
        apply SourceGraph.handoff r after _ last first none
        rw [source,context,afterFrame]
        dsimp only [nextWord]
        rw [source]
        rfl
      refine ⟨after,graph,afterFrame,first,ref,parentRef,none,?_,producer⟩
      have point : pos (-1) 1 1=Tile.Construction.Passes.Out.BtermLiftJ.P (-1,1,1) := by
        funext axis
        fin_cases axis <;> rfl
      rw [point] at move
      simpa only [afterFrame,NativeFrame.shift,endTile,copyTerminal,Fin.val_one,
        if_neg (by decide : ¬(1:Nat)=0)] using move
  obtain ⟨after,graph,afterFrame,first,ref,parentRef,none,move,producer⟩ :=firstTarget
  have afterPosition : after.position=r.frame.place (pos (-1) 18 8) := by
    change after.frame.place after.localMove.1=_
    rw [afterFrame,move,Tile.Construction.Tower.PredSeams.frame_shift_place]
    apply congrArg r.frame.place
    change pos 0 17 7 + Tile.Construction.Passes.Out.BtermLiftJ.P (-1,1,1)=pos (-1) 18 8
    funext axis
    fin_cases axis <;> decide
  have afterTile : after.tile=plainTile r.frame.turn endTile := by
    change after.localMove.2=_
    rw [move]
  have pred : after.predecessorLocal=pos (-1) 1 0 := by
    rw [Occurrence.predecessorLocal,dif_pos first,producer]
  have lastPosition:=copy_last r word p pass mode source last
  have parentPosition : r.position=after.predecessorPosition := by
    change r.frame.place r.localMove.1=after.frame.place after.predecessorLocal
    rw [lastPosition,afterFrame,pred,Tile.Construction.Tower.PredSeams.frame_shift_place]
    apply congrArg r.frame.place
    funext axis
    fin_cases axis <;> decide
  have input : after.inputFace=r.frame.direction Tile.Checker.TreeStock.zm := by
    change after.frame.direction (Tile.Construction.Select.Select.routeDirection after.localMove.1
        after.predecessorLocal)=_
    rw [move,pred,afterFrame]
    rfl
  have childPosition : (history.placement c).position=after.position := by
    exact (congrArg Prod.fst node).trans afterPosition.symm
  have childTile : (history.placement c).tile=after.tile :=
    (congrArg Prod.snd node).trans afterTile.symm
  obtain ⟨position,stock,positive,fresh⟩ :=Tile.Construction.Select.InteriorLift.birth_contact T c
      hc a ha parent
  rw [registered] at position positive fresh
  change (history.placement c).position=nbr r.position (raw.parent c).direction.opposite at position
  change 0<bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
      (history.placement c).tile
    (raw.parent c).direction.opposite at positive
  have direction : (raw.parent c).direction.opposite=r.frame.direction
      Tile.Checker.TreeStock.zp := by
    apply Tile.Construction.Prefix.StationRoute.nbr_dir_inj (p:=r.position)
    rw [←position,childPosition,afterPosition]
    change r.frame.place _=nbr (r.frame.place r.localMove.1)
      (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn Tile.Checker.TreeStock.zp)
    rw [lastPosition,Tile.Construction.Return.KeyedReturnContact.place_nbr]
    apply congrArg r.frame.place
    funext axis
    fin_cases axis <;> decide
  have reverse : after.inputFace.opposite=r.frame.direction Tile.Checker.TreeStock.zp := by
    rw [input]
    exact (Tile.Construction.Family.OwnedFrame.turnJ_opp r.frame.turn
        Tile.Checker.TreeStock.zm).symm
  have successor : SourceSuccessor r after := by
    refine ⟨graph,parentRef,parentPosition,?_,?_⟩
    · rw [input,afterPosition]
      change nbr (r.frame.place _) (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn
          Tile.Checker.TreeStock.zm)=_
      rw [Tile.Construction.Return.KeyedReturnContact.place_nbr]
      change r.frame.place _=r.frame.place r.localMove.1
      rw [lastPosition]
      apply congrArg r.frame.place
      funext axis
      fin_cases axis <;> decide
    · rw [direction,childTile,←reverse] at positive
      obtain ⟨label,parentFace,childFace⟩ :=Tile.Construction.Orientation.Projection.positive_faces
          _ _ _ positive
      exact ⟨label,by simpa only [Direction.opposite_opposite] using childFace,parentFace⟩
  exact ⟨after,successor,ref,parentRef,none,Prod.ext childPosition childTile⟩

/-- Every original COPY index, including all station blocks, every
emitted keyed-route move and its literal COPY1/TRAVEL handoff. -/
theorem raw_copy_node {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (word : WordVersion) (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (pass : Fin 2)
        (mode : Bool)
    (source : r.source=.copy word p pass mode) :
    ∃ after : Occurrence, SourceSuccessor r after ∧
      after.ref=.birth (history.rank c) ∧ after.parent=r.ref ∧ after.choice=none ∧
      ((history.placement c).position,(history.placement c).tile)=(after.position,after.tile) := by
  by_cases station : r.index.val<(Tile.Construction.Passes.Lift.PaintLiftCopy.copyStationsAt p pass
      mode 0 word.bits).length
  · exact copy_station_node T c hc a ha parent r registered word p pass mode source station
  · have done : (Tile.Construction.Passes.Lift.PaintLiftCopy.copyStationsAt p pass mode 0 word.bits).length≤r.index.val := by omega
    by_cases more : r.index.val+1<(r.source.moves r.frame.turn).length
    · exact copy_route_serial_node T c hc a ha parent r registered word p pass mode source done more
    · have last : r.index.val+1=(r.source.moves r.frame.turn).length := by have h:=r.index.isLt;omega
      exact copy_terminal_node T c hc a ha parent r registered word p pass mode source done last

theorem raw_copy_admitted_proof (raw : RawSkeleton history) {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (word : WordVersion) (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (pass : Fin 2)
        (mode : Bool)
    (source : r.source=.copy word p pass mode) : Admitted raw c (prevOf T c hc) := by
  obtain ⟨after,successor,ref,parentRef,none,node⟩ :=
    raw_copy_node T c hc a ha parent r registered word p pass mode source
  have binding:=(prevOf T c hc a ha).choice_bound
  rw [registered] at binding
  refine admit_birth raw c a ha (prevOf T c hc) parent (.outgoing after) node.symm
    (Tile.Construction.Select.SeamLifts.outgoing_none_bound after c ref none) trivial ?_ ?_ ?_
  · change after.parent=.birth (history.rank a)
    exact parentRef.trans binding.1
  · rw [registered]
    exact AuthSourceEdge.outgoing r after successor
  · intro d hd;cases hd

end Tile.Construction.Passes.Lift.LftCopyRegistration



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Lift in
open Tile.Construction.Passes.Lift.LftCopyRegistration in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock (pos) in
open Tile.Construction.Passes.Out.OutgoingSource in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Tower.BirthChain in
open Tile.Construction.Tower.BirthStep in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Select.SeamLifts (Admitted) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock (pos) in
open Tile.Construction.Passes.Out.OutgoingSource in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Tower.BirthChain in
open Tile.Construction.Tower.BirthStep in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Select.SeamLifts (Admitted) in
open Tile.Construction.Travel.TrvStationOrient (rot) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock (pos) in
open Tile.Construction.Passes.Out.OutgoingSource in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Tower.BirthChain in
open Tile.Construction.Tower.BirthStep in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Select.SeamLifts (Admitted) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock (pos) in
open Tile.Construction.Passes.Out.OutgoingSource in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Tower.BirthChain in
open Tile.Construction.Tower.BirthStep in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Select.SeamLifts (Admitted) in
open Tile.Construction.Passes.Lift.Lift1J (Parity Ent ents tag spellG spellG2 inLab relabel) in
open Tile.Construction.Passes.Lift.Lft1Control (State) in
open Tile.Construction.Travel.TrvStationOrient (rot) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock (pos) in
open Tile.Construction.Passes.Out.OutgoingSource in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Tower.BirthChain in
open Tile.Construction.Tower.BirthStep in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Select.SeamLifts (Admitted) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock (pos) in
open Tile.Construction.Passes.Out.OutgoingSource in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Tower.BirthChain in
open Tile.Construction.Tower.BirthStep in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Select.SeamLifts (Admitted) in
open Tile.Construction.Passes.Lift.Lift1RouteJ in
open Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership (actualE) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock (pos) in
open Tile.Construction.Passes.Out.OutgoingSource in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Tower.BirthChain in
open Tile.Construction.Tower.BirthStep in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Select.SeamLifts (Admitted) in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1} {finish : (simulator code hcode hseed).State} {history : SourceHistory code hcode hseed finish} (raw : RawSkeleton history) {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (word : WordVersion) (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (pass : Fin 2)
        (mode : Bool)
    (source : r.source=.copy word p pass mode),
    Admitted raw c (prevOf T c hc) :=
  @Tile.Construction.Passes.Lift.LftCopyRegistration.raw_copy_admitted_proof
end
