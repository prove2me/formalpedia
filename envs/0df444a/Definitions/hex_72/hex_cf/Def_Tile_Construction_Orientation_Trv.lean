-- Prove2me | Definitions.hex_72.hex_cf.Def_Tile_Construction_Orientation_Trv
-- name    : Tile_Construction_Orientation_Trv
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:40:33.392018+00:00
-- url     : https://prove2.me/theorems/72cfbe01-c31b-5bb4-9b84-838937e6189e
-- title:
--   Tile.Construction.Orientation.Trv
-- statement:
--   # 1. The sources -/.
--
--   Definition layer of module `Tile.Construction.Orientation.Trv` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/Trv.lean

/-
Orientation block, row 21: the F TRAVEL component
`Tile.Construction.Travel.TrvFamily.trvFamily` (stations + eleven keyed return routes + reset tail).

Sources are the three kinds of `trvFamily` tiles
(`Tile.Construction.Travel.TrvComponentOrient.mem_trv_cases`), each framed by
`Tile.Construction.Frames.Frozen.tile f` and retained in the installed stock U*:

* `.station`: the annotated station entries `strTile p s b en` of the context `(p, s, b)`;
* `.role`: the keyed-route role tiles `roleTile p k r`;
* `.tail`: the reset-tail heads `tail0Tile p k`.

`input` is the receiving face of the entry / role / head, framed.  `Case` is the `ConeLaw`
clause: the input, a TRV source child, or one of the named external children (the DELAY first
LU, the TDM first station, the TDN first LO3 reader).

No `sorry`, `axiom` or `native_decide`; no stock is enumerated.
-/

import Definitions.hex_71.hex_1c.Def_Tile_Construction_Orientation_Tdn
import Definitions.hex_c3.hex_1b.Def_Tile_Construction_Orientation_Tdm

set_option autoImplicit false

set_option linter.unusedSimpArgs false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedVariables false

namespace Tile.Construction.Orientation.Trv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl (State written step finalKey initial)

open Tile.Construction.Travel.TrvKey (Key)

open Tile.Construction.Family.SelectKeyedRoute (Port Role)

open Tile.Construction.Passes.Lift.Lift1J (Ent)

open Tile.Construction.Travel.J (GLab entsT tag dirG spellG)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock nonblank)

abbrev Parity := Tile.Construction.Passes.Delay.Control.Parity

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- The annotated-entry hypothesis of a station source: `en` is an entry of the context `(p, s, b)`.

This is a `Prop`-valued structure (not a `def`) on purpose.  Lean 4.33's
`LibrarySuggestions.SymbolFrequency` module export folds the type of every theorem of the module
(`foldRelevantConstants`), and for a *partially applied inductive constructor* it `whnf`s the
remaining argument types; a raw `t ∈ starInventory.stock` hypothesis overflows `maxRecDepth` there,
so the module write panics even though elaboration succeeded.  `whnf` stops at an inductive type,
so the wrapper keeps that fold cheap; the field `out` recovers the raw hypothesis.  The same
toolchain finding is recorded for row 20 in `CX/ds/OrientationDelay.REPORT.md`. -/
structure EnOk (p : Parity) (s : State) (b : Bool) (en : Ent) : Prop where
  /-- `en` is an entry of the context. -/
  out : en ∈ entsT p b (written s b)

/-- The retained-tile hypothesis of a source: the framed tile is in the installed star stock
(a structure, for the reason spelled out at `EnOk`). -/
structure StarOk (t : PhysicalTile 3 String) : Prop where
  /-- the framed tile is retained in the installed star stock. -/
  out : t ∈ starInventory.stock

/-- The block sources: the annotated station entries of every context `(p, s, b)`, the keyed
route roles, and the reset-tail heads, each framed and retained in U*. -/
inductive Src where
  | station (f : Fin 4) (p : Parity) (s : State) (b : Bool) (en : Ent)
      (hen : EnOk p s b en)
      (hmem : StarOk (Tile.Construction.Frames.Frozen.tile f
          (Tile.Construction.Travel.TrvStationOrient.strTile p s b en)))
  | role (f : Fin 4) (p : Parity) (k : Key) (r : Role)
      (hmem : StarOk (Tile.Construction.Frames.Frozen.tile f
          (Tile.Construction.Travel.TrvComponentOrient.roleTile p k r)))
  | tail (f : Fin 4) (p : Parity) (k : Key)
      (hmem : StarOk (Tile.Construction.Frames.Frozen.tile f
          (Tile.Construction.Travel.TrvComponentOrient.tail0Tile p k)))

/-- The physical tile of a source. -/
def tileRaw : Src → PhysicalTile 3 String
  | .station f p s b en _ _ => Tile.Construction.Frames.Frozen.tile f
                                  (Tile.Construction.Travel.TrvStationOrient.strTile p s b en)
  | .role f p k r _ => Tile.Construction.Frames.Frozen.tile f
                          (Tile.Construction.Travel.TrvComponentOrient.roleTile p k r)
  | .tail f p k _ => Tile.Construction.Frames.Frozen.tile f
                      (Tile.Construction.Travel.TrvComponentOrient.tail0Tile p k)

/-- The designated input face of a source: the framed receiving face. -/
def input : Src → Direction 3
  | .station f _ _ _ en _ _ => Tile.Construction.Travel.TrvStationOrient.rot f en.ind
  | .role f _ _ r _ => Tile.Construction.Travel.TrvStationOrient.rot f
                          (Tile.Construction.Travel.TrvComponentOrient.inR r)
  | .tail f _ _ _ => Tile.Construction.Travel.TrvStationOrient.rot f ym

/-- The DELAY first reader of the mode `μ`: the exact `dlyRenderedTile` of the DELAY LU at the
header state, named as the row-20 boundary (the row-20 block's sources are the idle terminals,
the continuing tail forks and the TRAVEL LU, not this LU). -/
def DlyChild (u : PhysicalTile 3 String) (e : Direction 3) : Prop :=
  ∃ (f : Fin 4) (μ : Tile.Construction.Passes.Delay.Control.Mode) (p : Parity),
    u = Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile f
      (Tile.Construction.Passes.Delay.Driver.luTile μ p
          Tile.Construction.Passes.Delay.Control.initial) ∧ e.opposite = zm

/-- The `ConeLaw` clause of one source. -/
def Case (s : Src) : Prop :=
  ∀ (u : PhysicalTile 3 String) (e : Direction 3), u ∈ starInventory.stock →
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw (tileRaw s) u e →
      e = input s ∨ (∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s') ∨ DlyChild u e ∨
      (∃ s' : Tile.Construction.Orientation.Tdm.Src, Tile.Construction.Orientation.Tdm.tileRaw s' =
          u ∧
        e.opposite = Tile.Construction.Orientation.Tdm.input s') ∨
      (∃ s' : Tile.Construction.Orientation.Tdn.Src, Tile.Construction.Orientation.Tdn.tileRaw s' =
          u ∧
        e.opposite = Tile.Construction.Orientation.Tdn.input s')

/-- Some entry of the local station has tile `t` and receives `l`. -/
def hasEnt (p : Parity) (b w : Bool) (t : PhysicalTile 3 Tile.Construction.Passes.Lift.Lift1J.LL)
    (l : Tile.Construction.Passes.Lift.Lift1J.LL) : Bool :=
  (entsT p b w).any fun n => Tile.Construction.Passes.Lift.Lift1J.tileEqB n.t t &&
      (Tile.Construction.Passes.Lift.Lift1J.inLab n == l)

/-- The level of a `lo` face label is either the LU hand-off `3` or a LO-tail index. -/
def loLevelOK (p : Parity) (b w : Bool) : Bool :=
  (entsT p b w).all fun en => Tile.Construction.Passes.Out.BtermLiftJ.dirs.all fun e =>
    match en.t e with
    | some (Tile.Construction.Passes.Lift.Lift1J.LL.lo _ n) =>
        decide (n = 3) || decide (n < (Tile.Construction.Passes.Lift.Lift1J.loPieceL p).length)
    | _ => true

open Tile.Construction.Passes.Fan.StructuralGuide (thisPoint prevPoint nextPoint toward)

open Tile.Construction.Passes.Lift.Lft1Guide (incoming outgoing)

open Tile.Construction.Travel.TrvSpelling (resetStartSpell resetTokenSpell paritySpell)

/-- A face label that is a `.lo false m` at a level other than the hand-off `3` does not occur. -/
def loFalseOK (p : Parity) (b w : Bool) : Bool :=
  (entsT p b w).all fun en => Tile.Construction.Passes.Out.BtermLiftJ.dirs.all fun e =>
    match en.t e with
    | some (Tile.Construction.Passes.Lift.Lift1J.LL.lo false m) => decide (m = 3)
    | _ => true

open Tile.Construction.Family.OwnedCore (Sep StemIn StemGrammar HeadIn Free)

/-- The literal heads of a dormant TRAVEL reset label: the `dormant-bad` token or a
`dormant-TRV.…` state name. -/
def dormantHeads : List String :=
  ["c43-r1-reset-start[e,dormant-bad]", "c43-r1-reset-start[o,dormant-bad]",
   "c43-r1-reset-start[e,dormant-TRV.", "c43-r1-reset-start[o,dormant-TRV."]

/-- The local station carries a `.reset` label only on the fork tile's `yp` face. -/
def resetOnlyYp (p : Parity) (b w : Bool) : Bool :=
  (entsT p b w).all fun en => Tile.Construction.Passes.Out.BtermLiftJ.dirs.all fun e =>
    match en.t e with
    | some Tile.Construction.Passes.Lift.Lift1J.LL.reset => decide (e = yp)
    | _ => true

/-- The literal root of the dormant namespace. -/
def dormantRoot : String := "c43-r1-reset-start["

/-- The four literal TDN reset prefixes. -/
def tdnTokens : List String :=
  ["c43-r1-reset-start[e,TDN", "c43-r1-reset-start[o,TDN",
   "c43-r1-reset-start[e,Q6SER", "c43-r1-reset-start[o,Q6SER"]

/-- The LIFT_1 local station carries `.reset` only at the fork's `yp` face. -/
def lftResetOnlyYp (p : Parity) (b w : Bool) : Bool :=
  (Tile.Construction.Passes.Lift.Lift1J.ents p b w).all fun en =>
      Tile.Construction.Passes.Out.BtermLiftJ.dirs.all fun e =>
    match en.t e with
    | some Tile.Construction.Passes.Lift.Lift1J.LL.reset => decide (e = yp)
    | _ => true

/-- A label with a separating stem is outside the dormant namespace, after any suffix. -/
def DPre (ℓ : String) : Prop := ∃ p : String, Sep p dormantHeads ∧ p.toList <+: ℓ.toList

/-- A label with a `dormantHeads`-separating stem. -/
def ZStem (l : String) : Prop := ∃ p rest, Sep p dormantHeads ∧ l = p ++ rest

abbrev FaceZ (F : Tile.Construction.Family.Family String) : Prop :=
    F.FaceLabelsIn (fun _ l => ZStem l)

end Tile.Construction.Orientation.Trv


