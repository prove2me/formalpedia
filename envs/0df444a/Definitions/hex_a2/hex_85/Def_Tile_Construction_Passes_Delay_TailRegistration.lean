-- Prove2me | Definitions.hex_a2.hex_85.Def_Tile_Construction_Passes_Delay_TailRegistration
-- name    : Tile_Construction_Passes_Delay_TailRegistration
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T10:48:48.514145+00:00
-- url     : https://prove2.me/theorems/a28584e5-9da8-53e8-ba38-49fe2955f83e
-- title:
--   Tile.Construction.Passes.Delay.TailRegistration
-- statement:
--   Retained original DELAY tail registration. The source-field lemmas.
--
--   Definition layer of module `Tile.Construction.Passes.Delay.TailRegistration` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/TailRegistration.lean

import Definitions.hex_df.hex_da.Def_Tile_Construction_Prefix_Source
import Definitions.hex_ff.hex_d1.Def_Tile_Construction_Passes_Delay_HeadGeometry

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.TailRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

noncomputable section

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.M

abbrev NoHash (s : String) : Prop := '#' ∉ s.toList

/-- Only actual route/west semantic labels are queried here. -/
def RouteQuery : Label → Prop
  | .route .. | .west _ => True
  | _ => False

/-- Exact source-label separation after independently chosen physical frames. -/
def Apart (s : String) : Prop :=
  ∀ (g : Label), RouteQuery g → ∀ j k : Fin 4,
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j ≠
        Tile.Construction.Labels.SourceSpell.frame s k

/-- A literal source prefix fixes a character before any dynamic payload. -/
def AvoidAt (s : String) (n : Nat) (c : Char) : Prop :=
  ∃ d, d ≠ c ∧ s.toList[n]? = some d

/-- Every nonblank face of an original physical source tile is separated. -/
def TileApart (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e=some l → Apart l

/-- Exactly the retained tail output alphabet, excluding its assigned
input tailFork and the excised prefix edges. -/
def RetainedQuery : Label → Prop
  | .west _ => True
  | .route _ _ _ (.lowerStart _) | .route _ _ _ .upperStart
  | .route _ _ _ (.lowerEdge _ _) | .route _ _ _ (.headEdge _) => True
  | _ => False

abbrev MovesApart (xs : List (Position 3 × PhysicalTile 3 String)) :=
  ∀ m ∈ xs, TileApart m.2

def retainedHeads : List String :=
  ["c43-r1-reset-lower[", "c43-r1-reset-upper[",
   "c43-r1-edge[lower,", "c43-r1-edge[head,",
   "c43-r1-reset-west-in[", "c43-r1-edge[west,", "c43-r1-reset-arrive["]

open Tile.Construction.Prefix.EvenSourceLabels

abbrev Lo3Apart (s : String) : Prop :=
  ∀(mu : Mode)(p : Parity)(state : DState)(r j : Fin 4),
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered (.north mu (.lo p state 3))
        r≠Tile.Construction.Labels.SourceSpell.frame s j

abbrev Lo3TileApart (t : PhysicalTile 3 String) : Prop :=
  ∀e l,t e=some l→Lo3Apart l

abbrev ZLo3Apart (t : PhysicalTile 3 String) : Prop :=
  ∀l,t zm=some l→Lo3Apart l

def lo3Heads : List String :=
  ["c43-r1-north[north17[base,lo[e,e:kDLY.","c43-r1-north[north17[base,lo[o,o:kDLY."]

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

open Tile.Construction.Passes.Out.OutgoingSource

abbrev TailDeposit (run : DelayRun) :=
  ∃ph bit first final,run.key=.deposit ph bit first final

abbrev tailNative (run : DelayRun) :=
  (Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece run.mode run.parity
      run.key 0 0
    run.word.bits.length).drop
    (Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints
        (32*(run.word.bits.length : Int)-1) 0 run.key).length

theorem tail_source_length (run : DelayRun) (deposit : TailDeposit run)
    (continuing : Tile.Construction.Passes.Delay.West.continuing run.key=true) (j : Fin 4) :
    ((SourcePiece.delayTail run deposit continuing).moves j).length=(tailNative run).length := by
  simp only [SourcePiece.moves,List.length_map]

def tailIndex (run : DelayRun) (deposit : TailDeposit run)
    (continuing : Tile.Construction.Passes.Delay.West.continuing run.key=true) (r : Occurrence)
    (source : r.source=.delayTail run deposit continuing) : Fin (tailNative run).length :=
  ⟨r.index.val,by
    have h:=congrArg (fun P : SourcePiece=>(P.moves r.frame.turn).length) source
    rw [tail_source_length] at h
    exact lt_of_lt_of_eq r.index.isLt h⟩

open Tile.Simulation Tile.Construction.Tower.History Tile.Construction.Prefix.Source

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {N : Nat}

/-- Original reversed source segments, with the original first flag. -/
abbrev tailSegments (run : DelayRun) (m : Nat) :=
  (List.range m).reverse.flatMap fun i =>
    Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece run.mode run.parity
        run.key
      (decide (i+1=run.word.bits.length)) (-1+32*((i+1 : Nat) : Int)) 0

abbrev tailHead (run : DelayRun) :=
  Tile.Construction.Passes.Delay.StructuralRouteContinuation.headPiece run.mode run.parity run.key
    (Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextLaunch run.mode run.parity
        run.key) (-1) 0

abbrev tailSegment (run : DelayRun) (m : Nat) :=
  Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece run.mode run.parity
      run.key
    (decide (m+1=run.word.bits.length)) (-1+32*((m+1 : Nat) : Int)) 0

/-- A source cut is an exact equality of the emitted full move list.
The prefix's last point is the already produced fork, not a new input
occupancy assumption. -/
abbrev TailSourceCut (run : DelayRun) (xs : List (PhysicalMove 3 Label)) (n : Nat) : Prop :=
  (∃m pre i, m<run.word.bits.length ∧ i<78 ∧
    xs=pre++tailSegment run m++tailSegments run m++tailHead run ∧
    n=pre.length+i ∧
    pre.getLast?.map Prod.fst=some (pos (-1+32*((m+1 : Nat) : Int)) 8 5)) ∨
  (∃pre i, i<(tailHead run).length ∧ xs=pre++tailHead run ∧
    n=pre.length+i ∧ pre.getLast?.map Prod.fst=some (pos (-1) 8 5))

/-- The two segment flags of tail column `m`: last column of the word, first column. -/
abbrev tailFirst (run : DelayRun) (m : Nat) : Bool := decide (m+1=run.word.bits.length)

abbrev tailFinal (m : Nat) : Bool := decide (m=0)

def tailLastHead : Fin (Tile.Construction.Passes.Delay.StructuralRouteGeometry.headPoints
    (-1) 0).length :=
  ⟨50,lt_of_lt_of_eq (by decide : 50<51)
      Tile.Construction.Passes.Delay.HeadGeometry.head_length.symm⟩

end

end Tile.Construction.Passes.Delay.TailRegistration


