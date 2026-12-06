-- Prove2me | Definitions.hex_71.hex_1c.Def_Tile_Construction_Orientation_Tdn
-- name    : Tile_Construction_Orientation_Tdn
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T18:23:52.994813+00:00
-- url     : https://prove2.me/theorems/711ceab7-388d-53af-b4f1-6b30bc8d8cbf
-- title:
--   Tile.Construction.Orientation.Tdn
-- statement:
--   Orientation cone, TDN: the F0 TDN component of every frame.
--
--   Definition layer of module `Tile.Construction.Orientation.Tdn` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/Tdn.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_41.hex_8a.Def_Tile_Construction_Orientation_Projection_grp

set_option autoImplicit false

namespace Tile.Construction.Orientation.Tdn

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock nonblank)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- The block sources: the annotated station/guide/fork entries of every pass and parity, and
the actual route block entries, each framed and retained in U*. -/
inductive Src where
  | station (f : Fin 4) (j : Pass) (p b : Bool) (en : Tile.Construction.Passes.Lift.Lift1J.Ent)
      (hen : en ∈ Tile.Construction.Passes.Tdn.StructJ.entsN p b)
      (hmem :
          Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdn.StationOrient.strTile
          j p b en) ∈ starInventory.stock)
  | route (f : Fin 4) (j : Pass) (p : Bool) (en : Tile.Construction.Passes.Tdn.RouteJ.EntR)
      (hen : en ∈ Tile.Construction.Passes.Tdn.RouteReceiving.actualE)
      (hmem : Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdn.RouteOrient.rTile
          j p en) ∈ starInventory.stock)

/-- The physical tile of a source. -/
def tileRaw : Src → PhysicalTile 3 String
  | .station f j p b en _ _ => Tile.Construction.Frames.Frozen.tile f
                                  (Tile.Construction.Passes.Tdn.StationOrient.strTile j p b en)
  | .route f j p en _ _ => Tile.Construction.Frames.Frozen.tile f
                              (Tile.Construction.Passes.Tdn.RouteOrient.rTile j p en)

/-- The designated input face of a source: the framed receiving face of its entry. -/
def input : Src → Direction 3
  | .station f _ _ _ en _ _ => Tile.Construction.Travel.TrvStationOrient.rot f en.ind
  | .route f _ _ en _ _ => Tile.Construction.Travel.TrvStationOrient.rot f en.ind

/-- The `ConeLaw` clause of one source: the input, a TDN source on its input, or an ordinary
HEAD source on its `zm` input (the pass-12 even hand-off). -/
def Case (s : Src) : Prop :=
  ∀ (u : PhysicalTile 3 String) (e : Direction 3), u ∈ starInventory.stock →
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw (tileRaw s) u e →
      e = input s ∨ (∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s') ∨
      (∃ h : Tile.Construction.Orientation.Head.Src, Tile.Construction.Orientation.Head.tileRaw h =
          u ∧
        e.opposite = Tile.Construction.Orientation.Head.input h)

section LaunchReceiver

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Prefix.EvenStation

/-- The launch label of the restored even HEAD LU, as a typed label. -/
def launchLabel : Label := .north (.lo false .head 3)

/-- The launch label as a String (the literal spelling of `launchLabel`). -/
def launchQ : String := "c43-r1-north[north17[base,lo[e,e:kQ6SER.HEAD,3]]]"

/-- The restored even HEAD LU tile. -/
def launchLU : PhysicalTile 3 String :=
  Tile.Construction.Prefix.EvenStation.spellTile (Tile.Construction.Prefix.EvenStation.reader .head
      false .lu)

/-- No even-parity level-3 LO constructor ((`lo false _ 3`), the launch level) at the
downward face. -/
def NoLaunch : Label → Prop
  | .north (.lo false _ n) => n ≠ 3
  | _ => True

/-- Constructor invariant on the downward face; other directions stay unrestricted. -/
def NoLaunchZm (t : PhysicalTile 3 Label) : Prop :=
  ∀ l, t zm = some l → NoLaunch l

end LaunchReceiver

section LaunchExtras

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Prefix.EvenStation

end LaunchExtras

section LaunchInstalled

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.State

open Tile.Construction.Labels.Inventory (Fam)

end LaunchInstalled

namespace NP

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Seed.RootedNative (NoStartIn)

/-- A literal stem `p` separates from the Q6SER port: `p` and `portLabel` are prefix
-incomparable. -/
def Sep (p : String) : Prop :=
  ¬ p.toList <+: launchQ.toList ∧ ¬ launchQ.toList <+: p.toList

instance (p : String) : Decidable (Sep p) := by unfold Sep; infer_instance

/-- `ℓ` begins with a literal stem separated from `portLabel`. -/
def Stem (ℓ : String) : Prop := ∃ p rest, Sep p ∧ ℓ = p ++ rest

section Lo

end Lo

set_option linter.unusedSimpArgs false

namespace FLCTrv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

/-- Every present face label of `t` begins with a separating stem. -/
def TileStem (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → Stem l

/-- Every placed tile of `L` has only stemmed face labels. -/
def AllStem (L : List (Position 3 × PhysicalTile 3 String)) : Prop :=
  ∀ x ∈ L, TileStem x.2

section TRV

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRV

section TRVStation

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvReader Tile.Construction.Travel.TrvStore Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide Tile.Construction.Travel.TrvStation

end TRVStation

section TRVRoute

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRVRoute

section DLY

open Tile.Construction.Passes.Delay.Core

end DLY

end FLCTrv

namespace FLCTdm

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

namespace TdmHard

/-- Every nonblank face of `t` carries a label with a separating stem. -/
def TileStem (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → Stem l

/-- Every placed tile of `L` has stems on all its faces. -/
def MovesStem (L : List Tile.Construction.Passes.Tdm.North.Move) : Prop := ∀ m ∈ L, TileStem m.2

end TdmHard

end FLCTdm

namespace FLCTdn

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core

namespace TdnStem

/-- Every present face of the tile carries a label with a separating stem. -/
def TS (t : PhysicalTile 3 String) : Prop := ∀ e l, t e = some l → Stem l

/-- An optional face value is absent or a stemmed label. -/
def OS (v : Option String) : Prop := ∀ l, v = some l → Stem l

/-- Every present face **other than `+z`** carries a separated label: the route head's
final `+z` launch is `nextLaunch j p`, which is `q6serLaunch (!p)` on pass twelve. -/
def TSz (t : PhysicalTile 3 String) : Prop := ∀ e l, t e = some l → e ≠ zp → Stem l

end TdnStem

end FLCTdn

end NP

namespace LftWalk

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Reader

open Tile.Construction.Passes.Lift.Lft1Store

open Tile.Construction.Passes.Lift.Lft1Return

open Tile.Construction.Passes.Lift.Lft1Guide

open Tile.Construction.Passes.Lift.Lft1Station

open Tile.Construction.Passes.Lift.Lft1Route

open Tile.Construction.Passes.Lift.Lft1Shear

abbrev H : List String := [launchQ]

abbrev PStem (s : String) : Prop :=
  Tile.Construction.Family.ProbeTailFSourceTransport.SepStem H s

abbrev Mixed (s : String) : Prop :=
  Tile.Construction.Family.ProbeTailFSourceExclusion.SourceOK H s

def TileIn (P : String → Prop) (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → P l

def AllIn (P : String → Prop) (xs : List Move) : Prop :=
  ∀ x ∈ xs, TileIn P x.2

section Generic

variable {P : String → Prop}

variable (hsh : ∀ g k, P (shearLabel g k))

include hsh

end Generic

end LftWalk

namespace Z10BWalk

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Labels.Inventory (r5Inventory)

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Seed.RootedNative (seedClosure seedLabel drpLabel XLabel)

open Tile.Construction.Seed.ClosureZLabels (ZLabel)

/-- A literal stem **separates from `tdnLaunch`**: the two are prefix-incomparable. -/
def TSep (p : String) : Prop :=
  ¬ launchQ.toList <+: p.toList ∧ ¬ p.toList <+: launchQ.toList

instance (p : String) : Decidable (TSep p) := by unfold TSep; infer_instance

/-- `ℓ` begins with a literal stem that separates from `tdnLaunch`. -/
def TStem (ℓ : String) : Prop := ∃ p rest, TSep p ∧ ℓ = p ++ rest

/-- `ℓ` literally begins with `P` (local copy of the census `Pre`). -/
def Pre (P ℓ : String) : Prop := ∃ rest, ℓ = P ++ rest

/-- Face labels of a family all separate from `tdnLaunch`. -/
abbrev FaceT (F : Tile.Construction.Family.Family String) : Prop :=
    F.FaceLabelsIn (fun _ ℓ => TStem ℓ)

namespace Z10BT

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

end Z10BT

end Z10BWalk

section LaunchAway

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.ProbeTailFSourceExclusion

open Tile.Construction.Family.ProbeTailFSourceTransport

open Tile.Construction.Family.F0TaggedCore

/-- The F alphabet is checked against the singleton launch head. -/
abbrev launchH : List String := [launchQ]

/-- The `SourceOK` class of the launch head. -/
abbrev LaunchOK (l : String) : Prop := SourceOK launchH l

end LaunchAway

section LaunchReceiverFinal

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamGroupA

open Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet

open Tile.Construction.Family.OwnedFamCbp

end LaunchReceiverFinal

/-- A search key for station labels: the `lo` bit is not spelled. -/
def key : Tile.Construction.Passes.Lift.Lift1J.LL → Tile.Construction.Passes.Lift.Lift1J.LL
  | .lo _ n => .lo false n
  | l => l

/-- Is the label a guide port? -/
def isGuide : Tile.Construction.Passes.Lift.Lift1J.LL → Bool
  | .guide _ => true
  | _ => false

/-- Some station entry of parity `p` receives a label with the key of `l`. -/
def present (p : Bool) (l : Tile.Construction.Passes.Lift.Lift1J.LL) : Bool :=
  (Tile.Construction.Passes.Tdn.StructJ.entsN p false).any
      (fun n => key (Tile.Construction.Passes.Lift.Lift1J.inLab n) == key l) ||
  (Tile.Construction.Passes.Tdn.StructJ.entsN p true).any
      (fun n => key (Tile.Construction.Passes.Lift.Lift1J.inLab n) == key l)

/-- The face search: every non-private, non-guide, non-reset face label of a station entry of
shape `(p, b)` is the receiving label (up to the `lo` bit) of some entry of shape `(p, _)`. -/
def stationFacesOK (p b : Bool) : Bool :=
  (Tile.Construction.Passes.Tdn.StructJ.entsN p b).all fun en =>
    Tile.Construction.Passes.Out.BtermLiftJ.dirs.all fun e =>
      match en.t e with
      | none => true
      | some l =>
          Tile.Construction.Passes.Lift.Lift1J.isPriv l || decide (e = en.ind) ||
            (match l with
              | .guide _ => true
              | .reset => true
              | .lo _ n => decide (n ≤ 3) && present p l
              | l => present p l)

open Tile.Construction.Passes.Fan.StructuralGuide (thisPoint prevPoint nextPoint toward)

/-- The search for the route's reset-tail entry. -/
def resetCk : Tile.Construction.Passes.Tdn.RouteJ.EntR → Bool
  | en => decide (en.ind = Tile.Checker.TreeStock.ym) &&
      (Tile.Construction.Passes.Tdn.RouteJ.inLabR en ==
          Tile.Construction.Passes.Lift.Lift1RouteJ.LR.resetStart)

end Tile.Construction.Orientation.Tdn


