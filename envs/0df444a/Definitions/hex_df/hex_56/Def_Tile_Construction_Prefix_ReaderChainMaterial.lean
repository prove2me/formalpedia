-- Prove2me | Definitions.hex_df.hex_56.Def_Tile_Construction_Prefix_ReaderChainMaterial
-- name    : Tile_Construction_Prefix_ReaderChainMaterial
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T04:12:11.984899+00:00
-- url     : https://prove2.me/theorems/df566e34-f7a2-57e4-a7f6-e4241b4ce968
-- title:
--   Tile.Construction.Prefix.ReaderChainMaterial
-- statement:
--   The delivered Q6SER schedule writes the initial CHAIN/PROBE material.
--
--   Definition layer of module `Tile.Construction.Prefix.ReaderChainMaterial` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/ReaderChainMaterial.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_29.hex_2b.Def_Tile_Construction_Prefix_PrefixReader
import Definitions.hex_a9.hex_41.Def_Tile_Construction_Probe_RowReset
import Definitions.hex_bf.hex_b5.Def_Tile_Construction_Return_WinnerReturnForced

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderChainMaterial

noncomputable section

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.PrefixReader (q6serDriver localMoves localMoves_fst order_parts)

open Tile.Construction.Chain.Chain

open Tile.Construction.Prefix.ReaderWord (qrun bitSym sepSym)

open Tile.Construction.Prefix.ReaderTriggerWord

open Tile.Construction.Prefix.ReaderBackwriteProducer (backwriteCell)

open Tile.Construction.Prefix.ReaderRetFrame

open Tile.Construction.Probe.Word (probeWord rowWord)

open Tile.Construction.Probe.RowReset (posCell pgCells)

/-- The Q6SER driver placed in the chain-anchored frame. -/
abbrev qDriver (C : ℕ) : Driver 3 Label := q6serDriver.offset (qFrame C)

/-- The actual Q6SER placements of a row `w`, in the chain frame. -/
def qSchedule (S : System 3 Label) (C : ℕ) (w : List Bool) : List S.Placement :=
  (qDriver C).passSchedule S qInitial w

/-- The cells written by the Q6SER schedule. -/
def qCells (S : System 3 Label) (C : ℕ) (w : List Bool) : Finset (Position 3) :=
  ((qSchedule S C w).map (fun pl => pl.position)).toFinset

/-- The inherited DRP/head stop of the chain, `cp 0 (-1,8,4)`. -/
def drpStop : Position 3 := pos (-1) 8 4

/-- The B-corner reader of RET in the chain frame. -/
def cbPos (C M : ℕ) : Position 3 :=
  Position.translate (retBase C M)
    (Tile.Construction.Return.Generated.cellPos Tile.Construction.Return.WinnerReturnForced.cbCell)

/-- The cells of a Q6SER station geometry as lattice triples. -/
def qgCells (g : ℕ) : List Cell := (qgeom g).map posCell

section Stations

variable {d : ℕ} {L : Type*} [DecidableEq L] (D : Driver d L)

end Stations

/-- Geometry determines station class: 0–3 ordinary, 4 trigger, 5–6 tail. -/
def qgeoClassB (s : QState) (b : Bool) : Bool :=
  decide (qgeoOf s b < 7) &&
  (!decide (qgeoOf s b ≤ 3) || decide (qcls s b = 0)) &&
  (!decide (qgeoOf s b = 4) || decide (qcls s b = 2)) &&
  (!decide (5 ≤ qgeoOf s b) || decide (qcls s b = 1))

/-- Every `qpost` state other than `BAD` is a copying tail station. -/
def qtailB (s : QState) (b : Bool) : Bool :=
  !qpost s || decide (s = .q_BAD) ||
    (decide (qcls s b = 1) && decide ((qdelta s b).1 = b) &&
      decide (qgeoOf s b = if b then 6 else 5))

section Delivered

variable (d0 d1 mark : Bool) (c : List (Bool × Bool))
  (fs : List (Bool × List (Bool × Bool))) (body : List BodySymbol) (ds : List Bool)

/-- The trigger station. -/
abbrev trig (ds : List Bool) : QState × Bool × List Bool :=
  ((.q_BODY_15_0_p00 : QState), false, triggerSuffix ds)

end Delivered

/-- The BACKWRITE material of the trigger geometry, in its station frame. -/
def triggerMaterial : List (Position 3) :=
  [pos (-98) 18 (-15), pos (-97) 25 (-10), pos (-96) 20 (-15),
   pos (-67) 18 (-16), pos (-35) 18 (-16), pos (-3) 18 (-16),
   pos (-94) 17 (-14), pos (-62) 19 (-14), pos (-30) 19 (-14), pos 2 19 (-14)]

section Coverage

variable (S : System 3 Label) (C M : ℕ) (d0 d1 mark : Bool) (c : List (Bool × Bool))
  (fs : List (Bool × List (Bool × Bool))) (body : List BodySymbol) (ds : List Bool)

end Coverage

/-- The reader cells of read bit `b`. -/
abbrev readerCells (b : Bool) : List (Position 3) :=
  ([.lu, .ln, .pb, .bl, .en, .branch, .branchBack, .branchLow] :
      List Tile.Construction.Prefix.PrefixStructuralReader.Role).map
    (Tile.Construction.Prefix.PrefixStructuralReader.readerPos b)

/-- The LO cell of written bit `w`. -/
abbrev loCell (w : Bool) : Position 3 :=
  Tile.Construction.Prefix.StationShift.northShift (Tile.Construction.Prefix.Store.sourceStoreY w)
      (pos 7 1 0)

/-- The cell check of `sepX bad · M`. -/
def sepCell (bad : ℤ → Bool) (M : List Cell) (p : Cell) : Bool :=
  M.all fun q => !(decide (p.2.1 = q.2.1) && decide (p.2.2 = q.2.2) &&
    decide ((p.1 - q.1) % 32 = 0) && bad ((p.1 - q.1) / 32))

end

end Tile.Construction.Prefix.ReaderChainMaterial


