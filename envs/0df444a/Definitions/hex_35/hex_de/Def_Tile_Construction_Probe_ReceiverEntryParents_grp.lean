-- Prove2me | Definitions.hex_35.hex_de.Def_Tile_Construction_Probe_ReceiverEntryParents_grp
-- name    : Tile_Construction_Probe_ReceiverEntryParents_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T13:31:39.643746+00:00
-- url     : https://prove2.me/theorems/35de5c96-ba83-5b69-a55a-bfd35e83bde0
-- title:
--   Probe.ReceiverEntryParents and 8 more modules
-- statement:
--   Definition layer of 9 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Probe.RowTransport`, `Tile.Construction.Probe.RowLedger`, `Tile.Construction.Probe.RowsAllCuts`, `Tile.Construction.Probe.TailOwnPlatform`, `Tile.Construction.Probe.RowsRegionalComplete`, `Tile.Construction.Probe.RetForeign`, `Tile.Construction.Probe.Receivers`, `Tile.Construction.Probe.Contact`, `Tile.Construction.Probe.ReceiverEntryParents`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Probe/RowTransport.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Probe/RowLedger.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Probe/RowsAllCuts.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Probe/TailOwnPlatform.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Probe/RowsRegionalComplete.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Probe/RetForeign.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Probe/Receivers.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Probe/Contact.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Probe/ReceiverEntryParents.lean

/-
Actual direct-parent cut material for PROBE, RESET, RET and CD from an earlier draft
checkpoint28 (source f0d0e6dfa769235cdc5be9098f0c3b7ace1036a4, supports
110412cc6097f3ab4cd1b62a2c2aaee67510fc29; original pin6a53cdd60e).
Verified by the designated CHECK: EXIT0/errors0/sorry0,9.67s; all four
indexed branch types, four inhabited-index witnesses and sixteen complete
standard axiom lists inspected. All 49 original statements retained;
four endpoint proof elaborations repaired without new premises or limits.
This covers the actual parent-position subcases, with the unchanged need
index and actual earlier raw parent. Other receiver cut sites remain separate.
-/

import Definitions.hex_52.hex_2a.Def_Tile_Construction_FrameZero_DropSourceInvariants_grp
import Definitions.hex_df.hex_da.Def_Tile_Construction_Prefix_Source
import Definitions.hex_47.hex_f7.Def_Tile_Construction_FrameZero_ProbeTailOwnBase
import Definitions.hex_43.hex_cb.Def_Tile_Construction_Probe_StationFaces
import Definitions.hex_46.hex_01.Def_Tile_ATAM_TranslateForcedPrefix
import Definitions.hex_ba.hex_d0.Def_Tile_Construction_Passes_Declared
import Definitions.hex_82.hex_65.Def_Tile_Construction_Labels_SelExhaustion

-- source: Tile.Construction.Probe.RowTransport
section

set_option autoImplicit false

namespace Tile.Construction.Probe.RowTransport

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.ATAM.TranslationDynamics

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Probe.Probe Tile.Construction.Probe.Reset

open Tile.Construction.Probe.Word Tile.Construction.Probe.RowFrame

/-- Translate a legal assembly inside the same inventory and glue system.
No claim about reachability from the original seed is part of this operation. -/
def shiftState (S : System 3 Label) (v : Position 3) (st : S.State) : S.State :=
  translateState v S st

/-- Move a globally forced prefix inside the fixed physical system. Its
starting state moves as well; this is a local coordinate operation. -/
def shiftPrefix {S : System 3 Label} {N : ℕ} (v : Position 3)
    (F : ForcedPrefix S N) : ForcedPrefix S N where
  state := (F.translate v).state
  pos := (F.translate v).pos
  tile := (F.translate v).tile
  legal := (F.translate v).legal
  next := (F.translate v).next
  unique := (F.translate v).unique

/-- Translate one scheduled placement without changing its physical tile. -/
def shiftPlacement (S : System 3 Label) (v : Position 3) (pl : S.Placement) : S.Placement :=
  { position := Position.translate v pl.position, tile := pl.tile }

end Tile.Construction.Probe.RowTransport



end

-- source: Tile.Construction.Probe.RowLedger
section

set_option autoImplicit false

namespace Tile.Construction.Probe.RowLedger

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen Tile.Construction.Passes.Driver

open Tile.Construction.Probe.Probe Tile.Construction.Probe.Reset

open Tile.Construction.Probe.Word Tile.Construction.Probe.RowFrame

/-- The exact positional effect of a schedule: every listed cell is written,
and no other cell is assigned to this stage. -/
def scheduleEffect {d : ℕ} {Label : Type*} [DecidableEq Label]
    (S : System d Label) (schedule : List S.Placement) : Effect d where
  mayWrite := (schedule.map (·.position)).toFinset
  mustWrite := (schedule.map (·.position)).toFinset
  must_subset := le_refl _

/-- The exact effect of row `k`, in the physical frame fixed by the chain
endpoint. The final handoff belongs to the following stage. -/
def probeEffect (S : System 3 Label) (n m : ℕ) (ds : List Bool) (k : ℕ) : Effect 3 where
  mayWrite := (rowDriver n m ds k).passCells S pInitial true (probeTail ds k)
  mustWrite := (rowDriver n m ds k).passCells S pInitial true (probeTail ds k)
  must_subset := le_refl _

/-- The reset schedule translated to the physical origin of its current row. -/
def resetScheduleAt (S : System 3 Label) (v : Position 3) (p : Parity) (r : ℕ) :
    List S.Placement :=
  (resetSchedule S p r).map (fun pl => ⟨Position.translate v pl.position, pl.tile⟩)

/-- The translated reset writes exactly its tail, column pass and head path;
the next row's LU handoff is excluded. -/
def resetEffectAt (S : System 3 Label) (v : Position 3) (p : Parity) (r : ℕ) : Effect 3 :=
  scheduleEffect S (resetScheduleAt S v p r)

/-- The finite positional part of the translated reset cut. Guides range over
all `r+1` stations, including both the head and final station. -/
def resetNeedAt (S : System 3 Label) (v : Position 3) (p : Parity) (r : ℕ) : CutNeed 3 where
  occupied := {Position.translate v (pos 31 1 0)} ∪
    (Finset.range (r + 1)).image (fun j => Position.translate v
      (Position.translate ((probeDriver p).origin j) (pos 31 8 6))) ∪
    {Position.translate v (Position.translate ((probeDriver p).origin r) (pos (-1) 8 4))}
  vacant := ((resetScheduleAt S v p r).map (·.position)).toFinset ∪
    {Position.translate v (resetExit p r).1}

end Tile.Construction.Probe.RowLedger



end

-- source: Tile.Construction.Probe.RowsAllCuts
section

set_option autoImplicit false

namespace Tile.Construction.Probe.RowsAllCuts

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Passes.Declared

open Tile.Construction.Prefix.Q6serGen Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Probe Tile.Construction.Probe.Reset

open Tile.Construction.Probe.Word Tile.Construction.Probe.RowFrame

open Tile.Construction.Probe.RowLedger Tile.Construction.Probe.RowTransport

/-- One generation is the real probe schedule followed by its translated reset. -/
def roundSchedule (S : System 3 Label) (n m : ℕ) (ds : List Bool) (k : ℕ) :
    List S.Placement :=
  (rowDriver n m ds k).passSchedule S pInitial (probeWord (rowWord ds k)) ++
    resetScheduleAt S (rowOffset n m ds k) (rowParity k) (probeTail ds k).length

/-- The exact finite effect of the two consecutive stages of one generation. -/
def roundEffect (S : System 3 Label) (n m : ℕ) (ds : List Bool) (k : ℕ) : Effect 3 :=
  scheduleEffect S (roundSchedule S n m ds k)

/-- The finite initial reserve excludes the terminal reset, which is never run. -/
def initialVacantReserve (S : System 3 Label) (n m : ℕ) (ds : List Bool) :
    Finset (Position 3) :=
  (Finset.range (val ds + 1)).biUnion
      (fun j => (rowDriver n m ds j).cutVacant pInitial true (probeTail ds j)) ∪
    (Finset.range (val ds)).biUnion (fun j =>
      (resetNeedAt S (rowOffset n m ds j) (rowParity j) (probeTail ds j).length).vacant)

/-- The carried head contact needed when the reset of row `k` is entered. -/
def resetHeadGuard (n m : ℕ) (ds : List Bool) (k : ℕ) : Position 3 :=
  Position.translate (rowOffset n m ds k)
    (Position.translate ((probeDriver (rowParity k)).origin (probeTail ds k).length)
      (pos (-1) 8 4))

/-- The exact chronological schedule from chain entry to row `k`. -/
def entrySchedule (S : System 3 Label) (n m : ℕ) (ds : List Bool) : ℕ → List S.Placement
  | 0 => (walkMoves n m).map (Move.toPlacement S)
  | k + 1 => entrySchedule S n m ds k ++ roundSchedule S n m ds k

end Tile.Construction.Probe.RowsAllCuts



end

-- source: Tile.Construction.Probe.TailOwnPlatform
section

set_option autoImplicit false

namespace Tile.Construction.Probe.TailOwnPlatform

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (zp)

open Tile.Construction.FrameZero.ApexSeamRepair (seamRepairAll)

open Tile.Construction.Frames.Frozen (label tile)

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

open Tile.Construction.Family.ProbeTailOwnStrings

open Tile.Construction.FrameZero.ProbeTailOwnFibre

open Tile.Construction.FrameZero.ProbeTailOwnClass

open Tile.Construction.FrameZero.ProbeTailOwnBase

/-- The v7g inventory. -/
abbrev Inv := Tile.Construction.Labels.Inventory.r5Inventory

/-- The installed (seam-repaired) inventory; its stock is the platform tile set. -/
abbrev InstInv := Tile.Construction.Platform.TileNumbering.installedInventory

/-- The installation map of the lane frame `j`. -/
abbrev inst (j : Fin 4) (u : PhysicalTile 3 String) : PhysicalTile 3 String :=
  seamRepairAll (tile j u)

/-- A system on the installed stock with the temperature-one bond law: `U.tileSet` is the
installed inventory and a bond is an equal nonblank label (the native simulator
`R5CodeData.simulator` on `Tile.Construction.Platform.TileNumbering.platform`). -/
structure OnPlatform (U : System 3 String) : Prop where
  tileSet : ∀ x, x ∈ U.tileSet ↔ x ∈ InstInv.stock
  bond : ∀ a b : GluePort String, 0 < U.glue.interactionLaw.strength a b ↔ a = b ∧ b.isSome

/-- The installed family `k` presents the label `m` on no face of any of its tiles. -/
def Absent (k : Inv.Fam) (m : String) : Prop :=
  ∀ x ∈ (InstInv.family k).stock, ∀ d, x d ≠ some m

/-- The catalogue constructors that may own an exposed P5 label: the Z10B frames (PROBE station
and reset, CHAIN), the structural Q6E frames (sharing the PROBE components), RACE55 (the apex
head at the terminal handoff, the seam forks) and F (the only family the phase-0 census did not
cover). -/
def Owner : Inv.Fam → Prop
  | .z10b _ => True
  | .q6e _ => True
  | .race55 _ => True
  | .f _ => True
  | _ => False

end Tile.Construction.Probe.TailOwnPlatform



end

-- source: Tile.Construction.Probe.RowsRegionalComplete
section

set_option autoImplicit false

namespace Tile.Construction.Probe.RowsRegionalComplete

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen Tile.Construction.Passes.Driver

open Tile.Construction.Probe.Probe Tile.Construction.Probe.Word

open Tile.Construction.Probe.RowFrame Tile.Construction.Probe.RowLedger

open Tile.Construction.Probe.RowsAllCuts Tile.Construction.Probe.CrossBlock

open Tile.Construction.Chain.Chain

/-- Chain, all continuing rounds, and the last probe pass, with no terminal
reset and no placement of the final exit. -/
def completeSchedule (S : System 3 Label) (n m : ℕ) (ds : List Bool) :
    List S.Placement :=
  entrySchedule S n m ds (val ds) ++
    (rowDriver n m ds (val ds)).passSchedule S pInitial
      (probeWord (rowWord ds (val ds)))

end Tile.Construction.Probe.RowsRegionalComplete



end

-- source: Tile.Construction.Probe.RetForeign
section

set_option autoImplicit false

namespace Tile.Construction.Probe.RetForeign

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace (PhysicalMove PhysicalTile)

/-- A literal separating from the BF namespace and from the SEED/DRP labels. -/
def Lit (p : String) : Prop := Tile.Construction.Labels.SelExhaustion.BSep p ∧
    Tile.Construction.Seed.RootedNative.Sep p

instance (p : String) : Decidable (Lit p) := by unfold Lit; infer_instance

variable {code : CanonicalTargetCode 2} (hcode : code.Valid) (hseed : code.seed.length = 1)
  (context : Tile.Construction.Prefix.Source.ReceiverContext code)

end Tile.Construction.Probe.RetForeign



end

-- source: Tile.Construction.Probe.Receivers
section

set_option autoImplicit false

namespace Tile.Construction.Probe.Receivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

open Tile.Construction.Probe.TailOwnPlatform (Inv InstInv inst Absent Owner)

open Tile.Construction.FrameZero.ProbeTailOwnFibre (turn Recv)

open Tile.Construction.FrameZero.ProbeTailOwnClass (P5Cls)

open Tile.Construction.FrameZero.ProbeTailOwnBase (oddLaunch evenLaunch)

open Tile.Construction.Prefix.ProbeReader (Label labelSpell physicalSpell)

open Tile.Construction.Probe.StationFaces (TS)

open Tile.Construction.Probe.StationChain (NonTerm)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

/-- The installed PROBE station tile of a typed station role in lane frame `j`. -/
def stile (j : Fin 4) (a : PhysicalTile 3 Label) : PhysicalTile 3 String :=
  inst j (Tile.Construction.FrameZero.Probe.repair (physicalSpell a))

/-- The installed PROBE reset tile of a reset role in lane frame `j`. -/
def rtile (j : Fin 4) (r : Tile.Construction.Prefix.ProbeResetLN.Role) : PhysicalTile 3 String :=
  inst j (Tile.Construction.Prefix.ProbeResetLN.faces r)

/-- The PROBE frame-zero alternatives of a receiver. -/
def ProbeAlt (y : PhysicalTile 3 String) (d : Direction 3) (ℓ : String) : Prop :=
  y ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock ∨ y ∈
      Tile.Construction.FrameZero.Probe.resetFamily.stock ∨
    (d = zp ∧ (ℓ = oddLaunch ∨ ℓ = evenLaunch))

end Tile.Construction.Probe.Receivers



end

-- source: Tile.Construction.Probe.Contact
section

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Tile.Construction.Probe.Contact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Probe.TailOwnPlatform (inst)

open Tile.Construction.FrameZero.ProbeTailOwnFibre (turn)

open Tile.Construction.Prefix.ProbeReader (Label labelSpell physicalSpell)

open Tile.Construction.Probe.StationFaces (TS inF IsRS Out)

open Tile.Construction.Probe.ResetFaces (rIn sendFace)

open Tile.Construction.Probe.Receivers (stile rtile ProbeAlt)

open Tile.Construction.Probe.StationChain (NonTerm)

open Tile.Construction.Prefix.ProbeResetLN (Role Port typedFaces)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

/-- An installed PROBE station role whose designated input is the given face. -/
def StationChild (j : Fin 4) (x : PhysicalTile 3 String) (d : Direction 3) : Prop :=
  ∃ a ∈ TS, x = stile j a ∧ turn j (inF a) = d

/-- An installed retained (non-guard) PROBE reset role whose designated input is the given face. -/
def ResetChild (j : Fin 4) (x : PhysicalTile 3 String) (d : Direction 3) : Prop :=
  ∃ r : Role, Tile.Construction.FrameZero.Probe.keepReset r = true ∧ r ≠ .guard ∧ x = rtile j r ∧
    turn j (rIn r) = d

/-- The terminal reset port of the final decision fork, on the face `e`. -/
def TerminalPort (j : Fin 4) (a : PhysicalTile 3 Label) (e : Direction 3) : Prop :=
  ∃ p, a yp = some (.resetStart p .terminalKey) ∧ e = turn j yp

open Tile.Construction.Prefix.ProbeTailRouteChainWire (W spellW launchS)

open Tile.Construction.Prefix.ProbeTailRouteChainTyped (spellTile TW sealInF sealOuts)

open Tile.Construction.Prefix.SealReceivers (frameRole cr ChainChild)

open Tile.Construction.Family.OwnedFrame (turnJ)

end Tile.Construction.Probe.Contact



end

-- source: Tile.Construction.Probe.ReceiverEntryParents
section

set_option autoImplicit false

namespace Tile.Construction.Probe.ReceiverEntryParentGeometry

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Driver (Driver)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

/-- First station parent, after suffix-origin cancellation. -/
def probeParentLocal (context : ReceiverContext code) (row : Nat) : Position 3 :=
  pos (32 * ((context.C : Int) - context.M) - 1) (17 * ((row : Int) + 1) + 1) (-14)

/-- KONN is the first C'/D' blocker, in the unchanged writer frame. -/
def cdParent (hcode : code.Valid) (hseed : code.seed.length = 1)
    (context : ReceiverContext code) : Position 3 :=
  context.cdPlace hcode hseed
    (Tile.Construction.Passes.Out.BtermLiftJ.P (Tile.Construction.Return.CdNativeJ.konnC +
        Tile.Construction.Return.CdNativeJ.sh context.cdWidth))

end

end Tile.Construction.Probe.ReceiverEntryParentGeometry



end


