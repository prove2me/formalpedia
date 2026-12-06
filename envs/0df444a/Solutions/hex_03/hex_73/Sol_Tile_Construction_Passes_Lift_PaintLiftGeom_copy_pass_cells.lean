-- Prove2me | solution 1 for Tile.Construction.Passes.Lift.PaintLiftGeom.copy_pass_cells
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T18:09:17.084283+00:00
-- url     : https://prove2.me/submissions/79ae8de7-7853-45f8-aa2d-d1f6d091b506

import Definitions.hex_97.hex_83.Def_Tile_Construction_Chain_LiftOutBox
import Theorems.hex_5f.hex_75.Thm_Tile_Construction_Passes_Lift_PaintLiftCopy_copy_pass_eq

set_option autoImplicit false
set_option relaxedAutoImplicit false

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

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint)

theorem allLab_sound {f : LL → Bool} {t : PhysicalTile 3 LL} (h : allLab f t = true)
    (e : Direction 3) (l : LL) (ht : t e = some l) : f l = true := by
  have := (List.all_eq_true.mp h) e (mem_dirs e)
  rw [ht] at this
  exact this

attribute [local irreducible] stockG

theorem P_P3 (q : Position 3) : P (P3 q) = q := by
  funext i
  fin_cases i <;> rfl

end Tile.Construction.Passes.Lift.Lift1J



end

-- source: Tile.Construction.Passes.Lift.Lift1J
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint)

attribute [local irreducible] stockG

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

section Route

variable {L' : Type} [DecidableEq L']

end Route

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

end Driver

theorem annotate_map : ∀ (pr : Pt) (L : List MoveL),
    (annotate pr L).map (fun en => (P en.c, en.t)) = L
  | _, [] => rfl
  | pr, m :: rest => by simp [annotate, P_P3, annotate_map]

theorem ents_map (p : Parity) (b w : Bool) :
    (ents p b w).map (fun en => (P en.c, en.t)) = stationL p b w := annotate_map _ _

theorem relabel_relabel {α β γ : Type} (g : β → γ) (h : α → β) (t : PhysicalTile 3 α) :
    relabel g (relabel h t) = relabel (g ∘ h) t := by
  funext e
  simp [relabel, Option.map_map]

section SourcePass

open Tile.Construction.Passes.Lift.Lft1Shear (shearGo shearMoves shifted crossesUp crossesDown crossedGlue beforeBridge afterBridge bridgeMoves stationAt stationRun shearedPass orderedPass)

@[simp] theorem pos_apply0 (x y z : ℤ) : pos x y z 0 = x := rfl

@[simp] theorem pos_apply1 (x y z : ℤ) : pos x y z 1 = y := rfl

@[simp] theorem pos_apply2 (x y z : ℤ) : pos x y z 2 = z := rfl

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

open Tile.Construction.Passes.Lift.Lift1J (Parity GLab globSys spellG spellG2 tag relabel relabelMove relabel_relabel ents exitCell exitTile t0Tile routeG readerTileL liftDriver tx lastOf template_copy)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR spellWR baseR spellR luTileR eT headE mvS sh32 routeR TR txR Low)

open Tile.Construction.Passes.Lift.PaintChain

open Tile.Construction.Passes.Lift.PaintLiftRaw

open Tile.Construction.Passes.Lift.PaintLiftPass (copyLU)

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

section Lift3Launch

open Tile.Construction.Labels.StringReplaceCertificate

open Tile.Construction.Passes.Lift.Lft1Spelling (paritySpell northPortSpell)

end Lift3Launch

end

end Tile.Construction.Passes.Lift.PaintLiftCopy



end

-- source: Tile.Construction.Passes.Lift.PaintLiftGeom
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PaintLiftGeom

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State step written initial)

open Tile.Construction.Passes.Lift.Lft1Shear (shearedPass)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Lift.CopyFamily (Pass Mode identityState identity_written)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Lift.Lift1J (Parity P3 stationL tx relabelMove ents_map)

open Tile.Construction.Passes.Lift.Lift1RouteJ (routeR TR LoR WR HR txR MoveR)

open Tile.Construction.Chain.LiftOutBox (stations route sx liftSt liftPre liftSegE liftSegW liftHead liftPass)

open Tile.Construction.Passes.Lift.PaintChain

open Tile.Construction.Passes.Lift.PaintLiftStation (stationsAt)

open Tile.Construction.Passes.Lift.PaintLiftCopy (copyStationsAt copy_pass_eq copy_station_spelled)

noncomputable section

/-- **The sheared local station sits on the generated station template.** -/
theorem station_cells (p : Parity) (b w : Bool) :
    (stationL p b w).map cellOf = liftSt (tabOdd p) b w := by
  cases p <;> cases b <;> cases w <;> decide +kernel

/-- The copy station sits on the template of shape `(p, b, b)`. -/
theorem copyStation_cells (p : Parity) (j : Pass) (mu : Mode) (b : Bool) :
    (Tile.Construction.Passes.Lift.CopyFamily.shearedStationPiece p j mu b).map cellOf =
        liftSt (tabOdd p) b b := by
  rw [← copy_station_spelled, List.map_map, identity_written]
  have h := congrArg (List.map cellOf) (ents_map p b b)
  rw [List.map_map, station_cells] at h
  exact h

/-- **The copy station list sits on the generated stations of shapes `(b, b)`.** -/
theorem copyStationsAt_cells (p : Parity) (j : Pass) (mu : Mode) :
    ∀ (bits : List Bool) (i : ℕ),
      (copyStationsAt p j mu i bits).map cellOf =
        stations (liftSt (tabOdd p)) i (bits.map fun b => (b, b))
  | [], _ => rfl
  | b :: w, i => by
      simp only [copyStationsAt, List.map_cons, stations, List.map_append, List.map_map]
      rw [copyStationsAt_cells p j mu w (i + 1)]
      congr 1
      rw [← copyStation_cells p j mu b, List.map_map]
      rfl

theorem tb_cells (odd : Bool) : TR.map cellOf = (liftPre odd).map (sx 31) := by
  cases odd <;> decide +kernel

theorem segE_cells (odd : Bool) : (LoR true ++ WR).map cellOf = (liftSegE odd).map (sx 31) := by
  cases odd <;> decide +kernel

theorem segW_cells (odd : Bool) : (LoR false ++ WR).map cellOf = (liftSegW odd).map (sx 31) := by
  cases odd <;> decide +kernel

theorem head_cells (odd : Bool) : HR.map cellOf = (liftHead odd).map (sx (-1)) := by
  cases odd <;> decide +kernel

theorem txR_cells (d : ℤ) (X : List MoveR) :
    (X.map (txR d)).map cellOf = (X.map cellOf).map (sx d) := by
  simp only [List.map_map]
  rfl

theorem sx_sx (d d' : ℤ) (c : Tile.Construction.Model.Scale.Pt) : sx d (sx d' c) =
    sx (d' + d) c := by
  simp only [sx]
  refine Prod.ext ?_ rfl
  simp only
  ring

theorem flatMap_congr_mem {α β : Type} (L : List α) (f g : α → List β)
    (h : ∀ a ∈ L, f a = g a) : L.flatMap f = L.flatMap g := by
  induction L with
  | nil => rfl
  | cons a L ih =>
      simp only [List.flatMap_cons, h a (by simp)]
      rw [ih (fun x hx => h x (by simp [hx]))]

theorem sx_shift (L : List Tile.Construction.Model.Scale.Pt) (d d' e : ℤ) (h : d' + d = e) :
    (L.map (sx d')).map (sx d) = L.map (sx e) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro c _
  simp only [Function.comp, sx_sx, h]

theorem blk_true_cells (odd : Bool) (i : ℕ) :
    (blk true i).map cellOf = (liftSegE odd).map (sx (32 * ((i + 1 : ℕ) : ℤ) - 1)) := by
  rw [blk, txR_cells, segE_cells, sx_shift]
  push_cast
  ring

theorem blk_false_cells (odd : Bool) (i : ℕ) :
    (blk false i).map cellOf = (liftSegW odd).map (sx (32 * ((i : ℤ) + 1) - 1)) := by
  rw [blk, txR_cells, segW_cells, sx_shift]
  ring

/-- **The sheared local route over `n ≥ 1` stations sits on the generated route.** -/
theorem route_cells (odd : Bool) (n : ℕ) (hn : 1 ≤ n) :
    (routeR n).map cellOf = route (liftPre odd) (liftSegE odd) (liftSegW odd) (liftHead odd) n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hr : (List.range (m + 1)).reverse = m :: (List.range m).reverse := by
    rw [List.range_succ, List.reverse_append]
    rfl
  have hT : (TR.map (txR (32 * ((m + 1 : ℕ) : ℤ) - 32))).map cellOf =
      (liftPre odd).map (sx (32 * ((m + 1 : ℕ) : ℤ) - 1)) := by
    rw [txR_cells, tb_cells, sx_shift]
    ring
  have hW : ((List.range m).reverse.flatMap fun i => blk (decide (i + 1 = m + 1)) i).map cellOf =
      (List.range (m + 1 - 1)).reverse.flatMap fun (k : ℕ) =>
        (liftSegW odd).map (sx (32 * ((k : ℤ) + 1) - 1)) := by
    rw [Nat.add_sub_cancel, List.map_flatMap]
    apply flatMap_congr_mem
    intro i hi
    have hi' : i < m := List.mem_range.mp (List.mem_reverse.mp hi)
    have hne : decide (i + 1 = m + 1) = false := decide_eq_false (by omega)
    rw [hne, blk_false_cells]
  have hE : (blk (decide (m + 1 = m + 1)) m).map cellOf =
      (liftSegE odd).map (sx (32 * ((m + 1 : ℕ) : ℤ) - 1)) := by
    rw [decide_eq_true rfl, blk_true_cells]
  have hR : routeR (m + 1) = TR.map (txR (32 * ((m + 1 : ℕ) : ℤ) - 32)) ++
      (blk (decide (m + 1 = m + 1)) m ++
        (List.range m).reverse.flatMap fun i => blk (decide (i + 1 = m + 1)) i) ++ HR := by
    rw [routeR, hr, List.flatMap_cons]
    rfl
  rw [hR, List.map_append, List.map_append, List.map_append, hT, hE, hW, head_cells odd, route]
  simp only [List.append_assoc]

/-- **The source copy pass sits on `liftPass` with the shapes `(b, b)`.** -/
theorem copy_pass_cells_proof (p : Parity) (j : Pass) (mu : Mode) (bits : List Bool) (hb : bits ≠ []) :
    (Tile.Construction.Passes.Lift.CopyFamily.shearedPass p j mu bits).map cellOf =
      liftPass (tabOdd p) (bits.map fun b => (b, b)) := by
  have hn : 1 ≤ bits.length := List.length_pos_of_ne_nil hb
  rw [copy_pass_eq p j mu bits hb, List.map_append, copyStationsAt_cells, liftPass,
    List.length_map, List.map_map,
    show cellOf ∘ relabelMove (Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
        (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu)) = cellOf
      from rfl,
    route_cells (tabOdd p) _ hn]

end

end Tile.Construction.Passes.Lift.PaintLiftGeom



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Lift in
open Tile.Construction.Passes.Lift.PaintLiftGeom in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lft1Control (State step written initial) in
open Tile.Construction.Passes.Lift.Lft1Shear (shearedPass) in
open Tile.Construction.Passes.Lift.Lft1Route (RouteKey) in
open Tile.Construction.Passes.Lift.CopyFamily (Pass Mode identityState) in
open Tile.Construction.Passes.Out.BtermLiftJ (P) in
open Tile.Construction.Passes.Lift.Lift1J (Parity P3 stationL tx relabelMove) in
open Tile.Construction.Passes.Lift.Lift1RouteJ (routeR TR LoR WR HR txR MoveR) in
open Tile.Construction.Chain.LiftOutBox (stations route sx liftSt liftPre liftSegE liftSegW liftHead liftPass) in
open Tile.Construction.Passes.Lift.PaintChain in
open Tile.Construction.Passes.Lift.PaintLiftStation (stationsAt) in
open Tile.Construction.Passes.Lift.PaintLiftCopy (copyStationsAt) in
theorem solution :
    ∀ (p : Parity) (j : Pass) (mu : Mode) (bits : List Bool) (hb : bits ≠ []),
    (Tile.Construction.Passes.Lift.CopyFamily.shearedPass p j mu bits).map cellOf =
      liftPass (tabOdd p) (bits.map fun b => (b, b)) :=
  @Tile.Construction.Passes.Lift.PaintLiftGeom.copy_pass_cells_proof
end
