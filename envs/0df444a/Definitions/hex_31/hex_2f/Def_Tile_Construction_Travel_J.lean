-- Prove2me | Definitions.hex_31.hex_2f.Def_Tile_Construction_Travel_J
-- name    : Tile_Construction_Travel_J
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T21:04:18.386739+00:00
-- url     : https://prove2.me/theorems/312f1f70-63f9-448b-9382-9207476f399f
-- title:
--   Tile.Construction.Travel.J
-- statement:
--   The R5 TRAVEL passes in a joint system.
--
--   Definition layer of module `Tile.Construction.Travel.J` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Travel/J.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_8c.hex_22.Def_Tile_Construction_Travel_TrvRoute
import Definitions.hex_d5.hex_cc.Def_Tile_Construction_Passes_Out_BtermLiftJ
import Aesop.Search.Queue
import Init.Classical
import Init.Control.Basic
import Init.Control.Id
import Init.Core
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.BitVec.Basic
import Init.Data.Bool
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Cast
import Init.Data.Char.Basic
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Fin.Lemmas
import Init.Data.Function
import Init.Data.Int.Basic
import Init.Data.Int.DivMod.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.List.Zip
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Lemmas
import Init.Data.Option.Basic
import Init.Data.Ord.Basic
import Init.Data.Repr
import Init.Data.String.Basic
import Init.Data.String.Bootstrap
import Init.Data.String.Decode
import Init.Data.String.Defs
import Init.Data.String.Extra
import Init.Data.String.FindPos
import Init.Data.String.Hashable
import Init.Data.String.Iter.Basic
import Init.Data.String.Iter.Intercalate
import Init.Data.String.Iterate
import Init.Data.String.Iterator
import Init.Data.String.Legacy
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.String.Length
import Init.Data.String.Modify
import Init.Data.String.OrderInstances
import Init.Data.String.Pattern.Basic
import Init.Data.String.Pattern.Char
import Init.Data.String.Pattern.Pred
import Init.Data.String.Pattern.String
import Init.Data.String.PosRaw
import Init.Data.String.Search
import Init.Data.String.Slice
import Init.Data.String.Stream
import Init.Data.String.Subslice
import Init.Data.String.Substring
import Init.Data.String.TakeDrop
import Init.Data.String.Termination
import Init.Data.String.ToSlice
import Init.Data.ToString.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Vector.Basic
import Init.Data.Zero
import Init.Ext
import Init.GetElem
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.Prelude
import Init.PropLemmas
import Init.SizeOf
import Init.Util
import Init.WF
import Init.WFExtrinsicFix
import Mathlib
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Star.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Monad
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.SProd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.Logic.Relation
import Mathlib.Order.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Directed
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.PropInstances
import Mathlib.Order.RelIso.Basic
import Mathlib.Order.SuccPred.Basic
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Antilipschitz

set_option autoImplicit false

namespace Tile.Construction.Travel.J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvSpelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

open Tile.Construction.Passes.Lift.Lift1J (LL relabel relabelMove spellW tile2L readerTileL readerPieceL startTileL startSecondTileL bridgeStartTileL northCornerTileL northRunTileL evenTerminalL oddTerminalL rawStorePieceL storeBridgeL changedStoreTileL nativeStorePieceL returnTileL returnBridgeL changedReturnTileL nativeReturnPathL evenLoTailL oddLoTailL changedLoTileL loPieceL nativeReturnPieceL nativeStationPieceL guideTileL guidePieceL forkTileL stationPieceL)

abbrev Parity := Tile.Construction.Passes.Delay.Control.Parity

abbrev Pt := Tile.Construction.Passes.Fan.StructuralGuide.Pt

/-- Base spelling of the non-shear local labels in the TRAVEL context
`(p, s, b)` (`Tile.Construction.Travel.TrvSpelling`): reader labels of the state `s`,
transition-private store/return/bridge labels of `transitionOf p s b`, LO tail,
guide and fork labels of the next state `step s b`. -/
def baseT (p : Parity) (s : State) (b : Bool) : LL → String
  | .lo nxt n => northPortSpell (.lo p (if nxt then step s b else s) n)
  | .ln e => northPortSpell (.ln p s e)
  | .bi => northPortSpell (.bi p s)
  | .cp => northPortSpell (.cp p s)
  | .branch b' => northPortSpell (.branch p s b')
  | .q b' => northPortSpell (.q p s b')
  | .d b' => northPortSpell (.d p s b')
  | .sa b' => northPortSpell (.sa p s b')
  | .store e => northPortSpell (.store (transitionOf p s b) (storeEdgeT e))
  | .northPath n => northPortSpell (.northPath (transitionOf p s b) n)
  | .evenJog e => northPortSpell (.evenJog (transitionOf p s b) e)
  | .evenDrop e => northPortSpell (.evenDrop (transitionOf p s b) e)
  | .oddRepair n => northPortSpell (.oddRepair (transitionOf p s b) n)
  | .returnPath n => northPortSpell (.returnPath (transitionOf p s b) n)
  | .bridge k o => northPortSpell (.bridge (transitionOf p s b) k o)
  | .guide g => guidePortSpell p (step s b) (guidePortT g)
  | .reset => resetStartSpell p (step s b)
  | .shear _ _ => ""
  | .missing => ""
where
  /-- The LIFT store edge names, read as TRAVEL store edge names. -/
  storeEdgeT : Tile.Construction.Passes.Lift.Lft1Spelling.StoreEdge → StoreEdge
    | .saSa2 => .saSa2
    | .saSb => .saSb
    | .sbSc => .sbSc
  /-- The LIFT guide ports, read as TRAVEL guide ports. -/
  guidePortT : Tile.Construction.Passes.Lift.Lft1Spelling.GuidePort → GuidePort
    | .entrance => .entrance
    | .edge i => .edge i
    | .fork => .fork

/-- **The source spelling of a TRAVEL station's local label** in context
`(p, s, b)` (shear labels never occur: TRAVEL is not sheared). -/
def spellT (p : Parity) (s : State) (b : Bool) : LL → String := spellW (baseT p s b)

section Mirror

open Tile.Construction.Travel.TrvReader (Role readerPos)

/-- The TRAVEL reader roles, read as the LIFT_1 reader roles. -/
def roleL : Role → Tile.Construction.Passes.Lift.Lft1Reader.Role
  | .lu => .lu
  | .ln => .ln
  | .pb => .pb
  | .bl => .bl
  | .en => .en
  | .branch => .branch
  | .branchBack => .branchBack
  | .branchLow => .branchLow

end Mirror

section Station

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint nextPoint)

/-- The TRAVEL changed return tile written over the LIFT_1 return geometry.
Both return namespaces index the same `Tile.Construction.Passes.Delay.Return` list, so this is
the TRAVEL tile up to definitional unfolding of the geometry aliases; stating it
over the LIFT_1 index keeps every later rewrite type-correct without unfolding
a dependent `Fin` domain. -/
def trvChangedReturnTileL (p : Parity) (s : State) (b : Bool)
    (i : Fin (Tile.Construction.Passes.Lift.Lft1Return.returnPoints p (written s b)).length) :
    PhysicalTile 3 String := fun e =>
  if Tile.Construction.Passes.Lift.Lft1Station.crossesDown p (written s b) i ∧ e = ym then
    some (northPortSpell (.bridge (transitionOf p s b) 1 false))
  else if Tile.Construction.Passes.Lift.Lft1Station.crossesIn p (written s b) i ∧ e = yp then
    some (northPortSpell (.bridge (transitionOf p s b) 1 true))
  else if e = Tile.Construction.Passes.Fan.StructuralGuide.toward
      (Tile.Construction.Passes.Lift.Lft1Return.returnPoint p (written s b) i)
      (Tile.Construction.Passes.Lift.Lft1Return.predecessor p (written s b) i) then
    some (northPortSpell (.returnPath (transitionOf p s b) i.val))
  else if e = Tile.Construction.Passes.Fan.StructuralGuide.toward
      (Tile.Construction.Passes.Lift.Lft1Return.returnPoint p (written s b) i)
      (Tile.Construction.Passes.Lift.Lft1Return.successor p (written s b) i) then
    some (if i.val + 1 <
        (Tile.Construction.Passes.Lift.Lft1Return.returnPoints p (written s b)).length then
      northPortSpell (.returnPath (transitionOf p s b) (i.val + 1))
    else northPortSpell (.lo p (step s b) 0))
  else none

end Station

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (Ent P3 dirTo annotate parentC inLab isPriv isCur isNxt guideInDir dirF loTileL recvF tileEqB allLab inOK faceOK readGuardC exitGuardC exitCell exitDir exitLab stepOK stationCk privLabs FaceF)

/-- The annotated unsheared station of shape `(p, b, w)`. -/
def entsT (p : Parity) (b w : Bool) : List Ent := annotate parentC (stationPieceL p b w)

/-- First and last entries: the LU at `(-1,1,1)` and the fork at `(31,1,0)`. -/
def endsOKT (p : Parity) (b w : Bool) : Bool :=
  (match (entsT p b w).head? with
    | some en => en.c == (-1, 1, 1) && tileEqB en.t (readerTileL false .lu)
    | none => false) &&
  (match (entsT p b w).getLast? with
    | some en => en.c == (31, 1, 0)
    | none => false)

/-- Slab bounds for the separation of consecutive stations (as
`Tile.Construction.Passes.Lift.Lift1J`): every cell has `-1 ≤ x ≤ 31`; cells at `x = -1` are low (`y
≥ 10` or `z ≤ 2`, not the parent cell); cells at `x = 31` are high (the fork cell, or `z ≥ 6`
with `y ≤ 9`). -/
def slabOKT (p : Parity) (b w : Bool) : Bool :=
  (entsT p b w).all fun en =>
    decide (-1 ≤ en.c.1 ∧ en.c.1 ≤ 31) &&
    (en.c.1 != -1 || (decide (10 ≤ en.c.2.1 ∨ en.c.2.2 ≤ 2) && en.c != parentC)) &&
    (en.c.1 != 31 || (en.c == (31, 1, 0) || decide (6 ≤ en.c.2.2 ∧ en.c.2.1 ≤ 9)))

/-- Distinct cells, off the guards and the parent cell. -/
def cellsOKT (p : Parity) (b w : Bool) : Bool :=
  decide ((entsT p b w).map Ent.c).Nodup &&
    ((entsT p b w).all fun en =>
      en.c != readGuardC b && en.c != (31, 1, 1) && en.c != (31, 2, 0) && en.c != parentC)

/-- **The per-shape check**: the station check for both finalities, distinct
private labels, distinct cells off the guards, the end entries, the slab. -/
def shapeOKT (p : Parity) (b w : Bool) : Bool :=
  stationCk p b false parentC (entsT p b w) && stationCk p b true parentC (entsT p b w) &&
    decide (privLabs (entsT p b w)).Nodup && cellsOKT p b w && endsOKT p b w && slabOKT p b w

/-- The entry of a station receiving a label. -/
def searchEnt (p : Parity) (b w : Bool) (l : LL) : Option Ent :=
  (entsT p b w).find? fun en => inLab en == l

/-- The receiving face of a private label, by search. -/
def searchDir (p : Parity) (b w : Bool) (l : LL) : Direction 3 :=
  ((searchEnt p b w l).map Ent.ind).getD xp

/-- The live route key of a final state (`finalKey s = some (.live k)`). -/
def liveKey (s : State) : Option Tile.Construction.Travel.TrvKey.Key :=
  match finalKey s with
  | some (.live k) => some k
  | _ => none

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

/-- Global semantic labels of the TRAVEL stations. -/
inductive GLab
  | rdr (p : Parity) (x : State) (l : LL)
  | prv (p : Parity) (s : State) (b : Bool) (l : LL)
  deriving DecidableEq

/-- Tag a local label in the context `(p, s, b)` with successor state `q`. -/
def tag' (p : Parity) (s : State) (b : Bool) (q : State) : LL → GLab
  | .lo nxt n => .rdr p (if nxt then q else s) (.lo false n)
  | .ln e => .rdr p s (.ln e)
  | .bi => .rdr p s .bi
  | .cp => .rdr p s .cp
  | .branch b' => .rdr p s (.branch b')
  | .q b' => .rdr p s (.q b')
  | .d b' => .rdr p s (.d b')
  | .sa b' => .rdr p s (.sa b')
  | .guide g => .rdr p q (.guide g)
  | .reset => .rdr p q .reset
  | l => .prv p s b l

/-- Tag a local label in the context `(p, s, b)`. -/
def tag (p : Parity) (s : State) (b : Bool) : LL → GLab := tag' p s b (step s b)

/-- The tag used for the receiver of a state-scoped label. -/
def tagFor (p : Parity) (x : State) : LL → LL → GLab
  | .branch b0 => tag p x b0
  | .q b0 => tag p x b0
  | .d b0 => tag p x b0
  | .sa b0 => tag p x b0
  | .lo _ n => if n = 3 then tag p x false else tag' p x false x
  | .ln _ => tag p x false
  | .bi => tag p x false
  | .cp => tag p x false
  | _ => tag' p x false x

/-- The stand-in for the keyed route's first tile (the reset tail), on the
next state `x`: only its receiving face. -/
def t0Tile (p : Parity) (x : State) : PhysicalTile 3 GLab :=
  fun e => if e = ym then some (.rdr p x .reset) else none

/-- **The receiver of a global label**: for a private label the entry of the
transition's station receiving it, for a state-scoped label its formula
tile, for the reset label the route stand-in. -/
def recvTile : GLab → Option (PhysicalTile 3 GLab)
  | .rdr p x .reset => some (t0Tile p x)
  | .rdr p x l => (recvF p l).map (relabel (tagFor p x l))
  | .prv p s b l => (searchEnt p b (written s b) l).map fun en => relabel (tag p s b) en.t

/-- The receiving face of a global label. -/
def dirG : GLab → Direction 3
  | .rdr _ _ l => dirF l
  | .prv p s b l => searchDir p b (written s b) l

/-- The tiles of the station of context `c`. -/
def ctxTiles (c : Parity × State × Bool) : List (PhysicalTile 3 GLab) :=
  (entsT c.1 c.2.2 (written c.2.1 c.2.2)).map fun en => relabel (tag c.1 c.2.1 c.2.2) en.t

/-- **The reference stock**: every station tile of every context `(p, s, b)`,
and the route stand-in of every state with a productive final key. -/
def stockG : Finset (PhysicalTile 3 GLab) :=
  (Finset.univ : Finset (Parity × State × Bool)).biUnion (fun c => (ctxTiles c).toFinset) ∪
    ((Finset.univ : Finset (Parity × State)).filter
      fun px => (liveKey px.2).isSome).image
      fun px => t0Tile px.1 px.2

attribute [local irreducible] stockG

theorem mem_stockG_t0 (p : Parity) (x : State)
    (h : (liveKey x).isSome = true) :
    t0Tile p x ∈ stockG := by
  unfold stockG
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Or.inr ⟨(p, x), h, rfl⟩

/-- Unit-strength glue on the global labels. -/
def refPhG : GluePhysics GLab := ⟨fun _ => 1⟩

/-- The seed state has a productive final key (closed fact, checked by the kernel). -/
theorem t0_live : (liveKey (⟨0, by decide⟩ : State)).isSome = true := by decide +kernel

/-- **The global reference system** (one-tile seed; only its receivers are
used). -/
def globSys : System 3 GLab :=
  Tile.Construction.Travel.TdnJ.oneTileSystem refPhG stockG (t0Tile .even ⟨0, by decide⟩)
    (mem_stockG_t0 _ _ t0_live)

/-- **The facts of one shape**, read from the per-shape checks. -/
structure ShapeFacts (p : Parity) (b w : Bool) : Prop where
  ck : ∀ final, stationCk p b final parentC (entsT p b w) = true
  nodup : (privLabs (entsT p b w)).Nodup
  cells : ((entsT p b w).map Ent.c).Nodup
  off : ∀ en ∈ entsT p b w,
    en.c ≠ readGuardC b ∧ en.c ≠ (31, 1, 1) ∧ en.c ≠ (31, 2, 0) ∧ en.c ≠ parentC
  head : ∃ en, (entsT p b w).head? = some en ∧ en.c = (-1, 1, 1) ∧ en.t = readerTileL false .lu
  last : ∃ en, (entsT p b w).getLast? = some en ∧ en.c = (31, 1, 0)
  slab : ∀ en ∈ entsT p b w, (-1 ≤ en.c.1 ∧ en.c.1 ≤ 31) ∧
    (en.c.1 = -1 → (10 ≤ en.c.2.1 ∨ en.c.2.2 ≤ 2) ∧ en.c ≠ parentC) ∧
    (en.c.1 = 31 → en.c = (31, 1, 0) ∨ (6 ≤ en.c.2.2 ∧ en.c.2.1 ≤ 9))

/-- All eight shapes checked. -/
def AllShapes : Prop := ∀ (p : Parity) (b w : Bool), ShapeFacts p b w

/-- The exit tile of the station `(p, s, b)`: the next station's LU
(non-final), or the keyed route's stand-in (final). -/
def exitTile (p : Parity) (s : State) (b final : Bool) : PhysicalTile 3 GLab :=
  if final then t0Tile p (step s b) else relabel (tag p (step s b) false) (readerTileL false .lu)

/-- **The station route of context `(p, s, b)`** in the reference system:
the tagged station, then its exit. -/
def routeG (p : Parity) (s : State) (b final : Bool) : List (PhysicalMove 3 GLab) :=
  (entsT p b (written s b)).map (fun en => (P en.c, relabel (tag p s b) en.t)) ++
    [(P (exitCell final), exitTile p s b final)]

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

variable {L' : Type} [DecidableEq L']

end Driver

/-- **The TRAVEL source spelling of the global labels.** -/
def spellG : GLab → String
  | .rdr p x (.lo _ n) => northPortSpell (.lo p x n)
  | .rdr p x (.guide g) => guidePortSpell p x (baseT.guidePortT g)
  | .rdr p x .reset => resetStartSpell p x
  | .rdr p x l => spellT p x false l
  | .prv p s b l => spellT p s b l

section Route

open Tile.Construction.Travel.TrvRoute (point prior)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints headPoints)

open Tile.Construction.Family.SelectKeyedRoute (Port Phase Role sourceFaces)

/-- Context-free labels of a keyed route. -/
inductive RL
  | rst
  | tailE (i : ℕ)
  | tailF
  | lowerS (first : Bool)
  | lowerE (first : Bool) (i : ℕ)
  | westI
  | westE (i : ℕ)
  | westA
  | upperS
  | headE (i : ℕ)
  | launch
  deriving DecidableEq

/-- **The source spelling of the route labels** of key `k` at parity `p`. -/
def spellRL (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) : RL → String
  | .rst => Tile.Construction.Travel.TrvRoute.resetStart p k
  | .tailE i => Tile.Construction.Travel.TrvRoute.tailEdge p k i
  | .tailF => Tile.Construction.Travel.TrvRoute.tailFork p k
  | .lowerS f => Tile.Construction.Travel.TrvRoute.lowerStart p k f
  | .lowerE f i => Tile.Construction.Travel.TrvRoute.lowerEdge p k f i
  | .westI => Tile.Construction.Travel.TrvRoute.westIn p k
  | .westE i => Tile.Construction.Travel.TrvRoute.westEdge p k i
  | .westA => Tile.Construction.Travel.TrvRoute.westArrive p k
  | .upperS => Tile.Construction.Travel.TrvRoute.upperStart p k
  | .headE i => Tile.Construction.Travel.TrvRoute.headEdge p k i
  | .launch => Tile.Construction.Travel.TrvRoute.nextLaunch p k

/-- Mirror of `Tile.Construction.Travel.TrvRoute.serialTile`. -/
def serialTileRL (xs : List Pt) (producer : Pt) (incoming : RL) (edge : ℕ → RL)
    (finalPort : Option (Direction 3 × RL)) (i : Fin xs.length) : PhysicalTile 3 RL :=
  let here := point xs i
  let prev := prior xs producer i
  let inLabel := if i.val = 0 then incoming else edge (i.val - 1)
  let outFace :=
    if h : i.val + 1 < xs.length then
      some (Tile.Construction.Passes.Fan.StructuralGuide.toward here (point xs ⟨i.val + 1, h⟩),
          edge i.val)
    else finalPort
  fun e =>
    if e = Tile.Construction.Passes.Fan.StructuralGuide.toward here prev then some inLabel
    else match outFace with
      | some (d, g) => if e = d then some g else none
      | none => none

/-- Mirror of `Tile.Construction.Travel.TrvRoute.serialPiece`. -/
def serialPieceRL (xs : List Pt) (producer : Pt) (incoming : RL) (edge : ℕ → RL)
    (finalPort : Option (Direction 3 × RL)) : List (Position 3 × PhysicalTile 3 RL) :=
  (List.finRange xs.length).map fun i =>
    let q := point xs i
    (pos q.1 q.2.1 q.2.2, serialTileRL xs producer incoming edge finalPort i)

def tailPieceRL (x : Int) : List (Position 3 × PhysicalTile 3 RL) :=
  serialPieceRL (tailPoints x 0 false) (x, 1, 0) .rst RL.tailE (some (xm, .tailF))

def tailForkTileRL : PhysicalTile 3 RL := fun e =>
  if e = xp then some .tailF
  else if e = zm then some (.lowerS true)
  else if e = zp then some .upperS
  else none

def lowerPieceRL (first : Bool) (x : Int) : List (Position 3 × PhysicalTile 3 RL) :=
  serialPieceRL (lowerPoints x 0 first) (x, 8, 5) (.lowerS first) (RL.lowerE first)
    (some (xm, .westI))

def westTileRL (i : Fin 30) : PhysicalTile 3 RL := fun e =>
  let incoming := if i.val = 0 then RL.westI else .westE (i.val - 1)
  let outgoing := if _h : i.val + 1 < 30 then RL.westE i.val else .westA
  if e = xp then some incoming else if e = xm then some outgoing else none

def westPieceRL (x : Int) : List (Position 3 × PhysicalTile 3 RL) :=
  (List.finRange 30).map fun i => (pos (x - 2 - (i.val : Int)) 8 5, westTileRL i)

def middleForkTileRL : PhysicalTile 3 RL := fun e =>
  if e = xp then some .westA
  else if e = zm then some (.lowerS false)
  else if e = zp then some .upperS
  else none

def headPieceRL : List (Position 3 × PhysicalTile 3 RL) :=
  serialPieceRL (headPoints (-1) 0) (-1, 8, 5) .upperS RL.headE (some (zp, .launch))

def segmentPieceRL (first : Bool) (j : Nat) : List (Position 3 × PhysicalTile 3 RL) :=
  let x : Int := 32 * (j : Int) - 1
  lowerPieceRL first x ++ westPieceRL x ++ [(pos (x - 32) 8 5, middleForkTileRL)]

/-- **Mirror of the source route** `Tile.Construction.Travel.TrvRoute.routePiece p k n0`. -/
def routePieceRL (n0 : Fin 5) : List (Position 3 × PhysicalTile 3 RL) :=
  let n := n0.val + 1
  let xLast : Int := 32 * (n : Int) - 1
  tailPieceRL xLast ++ [(pos xLast 8 5, tailForkTileRL)] ++
    ((List.range n).reverse.flatMap fun i =>
      let j := i + 1
      segmentPieceRL (decide (j = n)) j) ++
    headPieceRL

/-- The source route ports, read as route labels. -/
def portRL : Port → RL
  | .tailEdge i => .tailE i.val
  | .tailFork => .tailF
  | .resetLower .first => .lowerS true
  | .resetLower .middle => .lowerS false
  | .lowerEdge .first i => .lowerE true i.val
  | .lowerEdge .middle i => .lowerE false i.val
  | .resetWestIn => .westI
  | .westEdge i => .westE i.val
  | .resetArrive => .westA
  | .resetUpper => .upperS
  | .headEdge i => .headE i.val
  | .launch => .launch

/-- The reset-tail head: the route's first tile, receiving the reset start on
`ym` from the last station's fork `(31,1,0)`, producing the tail's edge `0` on
`zp` (in `Tile.Construction.Passes.Out.BtermLiftJ` the stand-in `standTile`). -/
def tail0RL : PhysicalTile 3 RL := fun e =>
  if e = ym then some .rst else if e = zp then some (.tailE 0) else none

open Tile.Construction.Passes.Out.BtermLiftJ (bodyM headCell sh toMove) in
/-- **The keyed return over `m + 1` stations, with route labels**: the
reset-tail head at the station handoff cell, then `Tile.Construction.Passes.Out.BtermLiftJ.bodyM m`
with its ports read by `portRL`. -/
def outRouteRL (m : ℕ) : List (Position 3 × PhysicalTile 3 RL) :=
  (P (headCell m), tail0RL) :: (bodyM m).map (relabelMove portRL)

/-- Bounded equality of move lists (coordinates and the six faces). -/
def moveEqB (a b : Position 3 × PhysicalTile 3 RL) : Bool :=
  a.1 0 == b.1 0 && a.1 1 == b.1 1 && a.1 2 == b.1 2 && dirs.all fun e => a.2 e == b.2 e

def movesEqB : List (Position 3 × PhysicalTile 3 RL) → List (Position 3 × PhysicalTile 3 RL) → Bool
  | [], [] => true
  | a :: A, b :: B => moveEqB a b && movesEqB A B
  | _, _ => false

/-- The spelling of the keyed-return ports for key `k` at parity `p`. -/
def portSpell (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) : Port → String :=
  spellRL p k ∘ portRL

/-- **The TRAVEL keyed route over `m + 1` stations** (any `m`): the reset-tail
head and the spelled keyed return, ending with the head's last tile. -/
def trvRoute (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (m : ℕ) :
    List (Position 3 × PhysicalTile 3 String) :=
  (outRouteRL m).map (relabelMove (spellRL p k))

end Route

section RouteJ

open Tile.Construction.Family.SelectKeyedRoute (Port Role sourceFaces)

open Tile.Construction.Passes.Out.BtermLiftJ (blockersL cellsM luTile luEntry toMove sh bodyM headCell)

variable {L' : Type} [DecidableEq L']

end RouteJ

section Seams

open Tile.Construction.Travel.TrvKey (Key Mode receiver)

open Tile.Construction.Travel.TrvRoute (nextLaunch trvLaunch tdnLaunch resetStart)

end Seams

end Tile.Construction.Travel.J


