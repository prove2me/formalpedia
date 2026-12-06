-- Prove2me | Definitions.hex_b9.hex_34.Def_Tile_Construction_Prefix_EvenDoubleReturnReceivers
-- name    : Tile_Construction_Prefix_EvenDoubleReturnReceivers
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:25:55.467748+00:00
-- url     : https://prove2.me/theorems/b93436ec-1abd-48f0-a8fc-c32275070265
-- title:
--   Tile.Construction.Prefix.EvenDoubleReturnReceivers
-- statement:
--   Original even DOUBLE and RETURN receivers: CP02 candidate.
--
--   Definition layer of module `Tile.Construction.Prefix.EvenDoubleReturnReceivers` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/EvenDoubleReturnReceivers.lean

import Definitions.hex_43.hex_22.Def_Tile_Construction_Prefix_SealReceivers_grp
import Aesop.Search.Queue
import Aesop.Tree.UnsafeQueue
import Batteries.Data.Fin.Lemmas
import Batteries.Data.MLList.Basic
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
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.BasicAux
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.List.Sort.Basic
import Init.Data.List.Sublist
import Init.Data.List.Zip
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Log2
import Init.Data.Nat.ToString
import Init.Data.Option.Basic
import Init.Data.Option.Lemmas
import Init.Data.Ord.Basic
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.Rat.Basic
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
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.String.Lemmas.Splits
import Init.Data.String.Lemmas.StringOrder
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
import Init.Data.Sum.Basic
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
import Init.System.IO
import Init.Tactics
import Init.Util
import Init.WF
import Init.WFExtrinsicFix
import Lean
import Lean.Elab.DocString.Builtin
import Lean.Elab.Tactic
import Lean.Elab.Tactic.Omega
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Hom.Defs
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
import Mathlib.Algebra.Order.CauSeq.Basic
import Mathlib.Algebra.Order.CauSeq.Completion
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Ring.Rat
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Int
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Countable.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Monad
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Option.Basic
import Mathlib.Data.Option.NAry
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Notation
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rel
import Mathlib.Data.SProd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Basic
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.ExistsUnique
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Relation
import Mathlib.Order.Basic
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Directed
import Mathlib.Order.Disjoint
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Fin.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.Lex
import Mathlib.Order.Notation
import Mathlib.Order.OrderDual
import Mathlib.Order.PiLex
import Mathlib.Order.PropInstances
import Mathlib.Order.RelClasses
import Mathlib.Order.RelIso.Basic
import Mathlib.Order.SetNotation
import Mathlib.Order.SuccPred.Basic
import Mathlib.Order.TypeTags
import Mathlib.Order.WithBot
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import Mathlib.Topology.Bornology.Basic
import Mathlib.Topology.Bornology.Constructions
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Induced
import Mathlib.Topology.EMetricSpace.Defs
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order
import Mathlib.Topology.UniformSpace.Basic
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.OfFun
import Std.Data.String.ToNat
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.NativeDouble

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station (wrapNative nativeStoreTile nativeReturnTile nativeLoTile firstGuideTile patchedGuidePiece forkTile)

open Tile.Construction.Prefix.EvenStation (doublePoint doublePoints doubleTile doublePiece reader native spellTile evenSpell family)

open Tile.Construction.Prefix.EvenRoute

abbrev height (s : State) (b : Bool) : Int := sourceStoreY (step s b).1

def prev (y : Int) (i : Fin 28) : Pt :=
  if i.val=0 then (2,y,0) else doublePoint y ⟨i.val-1,by omega⟩

def next (y : Int) (i : Fin 28) : Pt :=
  if h : i.val+1<28 then doublePoint y ⟨i.val+1,h⟩ else (3,y,0)

def input (i : Fin 28) : Direction 3 :=
  if i.val<14 then zp else if i.val=14 then xm else zm

def output (i : Fin 28) : Direction 3 :=
  if i.val<13 then zm else if i.val=13 then xp else zp

def inputPort (s : State) (b : Bool) (i : Fin 28) : Label :=
  if i.val=0 then .doubleIn false s b else .doubleEdge false s b ⟨i.val-1,by omega⟩

def query (s : State) (b : Bool) (i : Fin 28) : Label :=
  if i.val+1<28 then .doubleEdge false s b ⟨i.val,by omega⟩ else .doubleOut false s b

def position (s : State) (b : Bool) (i : Fin 28) : Position 3 :=
  let q := doublePoint (height s b+1) i
  pos q.1 q.2.1 q.2.2

def move (s : State) (b : Bool) (i : Fin 28) : PhysicalMove 3 Label :=
  (position s b i,doubleTile s b i)

def spelledMove (s : State) (b : Bool) (i : Fin 28) : PhysicalMove 3 String :=
  (position s b i,spellTile (doubleTile s b i))

def spellMove (m : PhysicalMove 3 Label) : PhysicalMove 3 String := (m.1,spellTile m.2)

def nextMove (s : State) (b : Bool) (i : Fin 28) : PhysicalMove 3 Label :=
  if h : i.val+1<28 then move s b ⟨i.val+1,h⟩
  else Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.returnFirst s b

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.NativeDouble

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.NativeDouble

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station (wrapNative nativeStoreTile nativeReturnTile nativeLoTile firstGuideTile patchedGuidePiece forkTile)

open Tile.Construction.Prefix.EvenStation (doublePoint doublePoints doubleTile doublePiece reader native spellTile evenSpell family)

open Tile.Construction.Prefix.EvenRoute

/-- Projection of the unwrapped source constructor, not a spelling decoder. -/
def edgeKey : Label → Option (Bool × State × Bool × Fin 29)
  | .doubleEdge p s b i => some (p,s,b,i)
  | _ => none

def NoDouble (t : PhysicalTile 3 Label) : Prop := ∀ d,(t d).bind edgeKey=none

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.NativeDouble

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnSource

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (height wrapped)

/-- The actual source after its first RETURN point.  This decomposition is
structural: the long descending section remains a range map. -/
def tailPoints (w : Bool) : List Pt :=
  (if w then [(3,17,0),(3,18,0)] else []) ++
  [(3,18,1),(3,18,2),(3,18,3)] ++
  (List.range 17).map (fun k => (3,17-(k : Int),3)) ++
  [(3,1,2),(3,1,1),(3,1,0),(4,1,0)]

/-- Original (unshifted) source indices. -/
abbrev PathIndex (s : State) (b : Bool) :=
  Fin (returnPoints false (step s b).1).length

abbrev pathMove (s : State) (b : Bool) (i : PathIndex s b) : PhysicalMove 3 Label :=
  Tile.Construction.Prefix.EvenStoreReceivers.NativeFibre.returnMove s b i

def bridgeMove (s : State) (b : Bool) : PhysicalMove 3 Label :=
  ((returnBridge false s b).1,
    nativeReturnTile false s b (returnBridge false s b).1 (returnBridge false s b).2)

/-- One role for every original path index; the shift inserts its existing
bridge immediately after the crossing source index. -/
inductive ReturnRole (s : State) (b : Bool) where
  | path (i : PathIndex s b)
  | bridge
  deriving DecidableEq

def roleMove (s : State) (b : Bool) : ReturnRole s b → PhysicalMove 3 Label
  | .path i => pathMove s b i
  | .bridge => bridgeMove s b

def roleBlock (s : State) (b : Bool) (i : PathIndex s b) : List (ReturnRole s b) :=
  if crossesDown false (step s b).1 i then [.path i,.bridge] else [.path i]

def roles (s : State) (b : Bool) : List (ReturnRole s b) :=
  (List.finRange (returnPoints false (step s b).1).length).flatMap (roleBlock s b)

def nativeSource (s : State) (b : Bool) : List (PhysicalMove 3 Label) :=
  (shiftedReturnPiece false s b).map fun (q,t) =>
    (q,nativeReturnTile false s b q t)

def spellMove (m : PhysicalMove 3 Label) : PhysicalMove 3 String :=
  (m.1,spellTile m.2)

/-- The short source prefix before the long descending section. -/
def prefixPoints (w : Bool) : List Pt :=
  (if w then [(3,sourceStoreY w,0),(3,17,0),(3,18,0)]
    else [(3,sourceStoreY w,0)]) ++ [(3,18,1),(3,18,2),(3,18,3)]

def lowPoints : List Pt := [(3,1,2),(3,1,1),(3,1,0),(4,1,0)]

theorem returnPoints_sections (w : Bool) :
    returnPoints false w = prefixPoints w ++
      (List.range 17).map (fun k => (3,17-(k : Int),3)) ++ lowPoints := by
  simp only [returnPoints,Bool.false_eq_true,if_false,evenReturnPoints,
    prefixPoints,lowPoints,List.append_assoc]

/-- Nat-indexed form of the same source sections. The original public
section equality is retained above; this only normalizes its list coercion. -/
theorem returnPoints_sections_nat (w : Bool) :
    returnPoints false w = prefixPoints w ++
      (List.range 17).map (fun k : Nat => (3,17-(k : Int),3)) ++ lowPoints := by
  have hmap (xs : List Nat) :
      (xs.flatMap (fun k : Nat => [(k : Int)])).map
          (fun k : Int => ((3 : Int),17-k,(3 : Int))) =
        xs.map (fun k : Nat => ((3 : Int),17-(k : Int),(3 : Int))) := by
    induction xs with
    | nil => rfl
    | cons k xs ih =>
      simp only [List.flatMap_cons,List.cons_append,List.nil_append,
        List.map_cons,ih]
  have hs := returnPoints_sections w
  change returnPoints false w = prefixPoints w ++
    ((List.range 17).flatMap (fun k : Nat => [(k : Int)])).map
      (fun k : Int => ((3 : Int),17-k,(3 : Int))) ++ lowPoints at hs
  rw [hmap] at hs
  exact hs

theorem prefix_length (w : Bool) :
    (prefixPoints w).length = if w then 6 else 4 := by
  cases w <;> simp [prefixPoints]

theorem prefix_y (w : Bool) (p : Pt) (hp : p ∈ prefixPoints w) :
    sourceStoreY w ≤ p.2.1 := by
  cases w with
  | false =>
    simp only [prefixPoints,Bool.false_eq_true,if_false,List.mem_append,
      List.mem_cons,List.not_mem_nil,or_false,or_assoc] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num [sourceStoreY]
  | true =>
    simp only [prefixPoints,if_true,List.mem_append,List.mem_cons,
      List.not_mem_nil,or_false,or_assoc] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [sourceStoreY]

theorem low_y (p : Pt) (hp : p ∈ lowPoints) : p.2.1=1 := by
  simp only [lowPoints,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> rfl

/-- The unique raw source index immediately below the north-shift line.
The proof isolates one range-map index; it does not enumerate path indices. -/
theorem below_index_get (w : Bool) (n : Nat) (p : Pt)
    (hn : n < (returnPoints false w).length)
    (he : (returnPoints false w)[n]? = some p)
    (hy : p.2.1=sourceStoreY w-1) : n=if w then 8 else 4 := by
  rw [returnPoints_sections_nat,List.append_assoc] at he
  by_cases hp : n < (prefixPoints w).length
  · rw [List.getElem?_append_left hp,List.getElem?_eq_getElem hp] at he
    have hm : p ∈ prefixPoints w := by
      rw [←Option.some.inj he]
      exact List.getElem_mem hp
    have h := prefix_y w _ hm
    omega
  · have hp' : (prefixPoints w).length ≤ n := Nat.le_of_not_gt hp
    rw [List.getElem?_append_right hp'] at he
    by_cases hm : n-(prefixPoints w).length < 17
    · have hm' : n-(prefixPoints w).length <
          ((List.range 17).map (fun k : Nat => ((3 : Int),17-(k : Int),(3 : Int)))).length := by
        simpa using hm
      rw [List.getElem?_append_left hm',List.getElem?_eq_getElem hm'] at he
      simp only [List.getElem_map,List.getElem_range] at he
      have hy' := congrArg (fun p : Pt => p.2.1) (Option.some.inj he)
      rw [hy] at hy'
      have hlen := prefix_length w
      cases w <;> simp only [sourceStoreY,Bool.false_eq_true,if_false,if_true]
                      at hy' hlen ⊢ <;> omega
    · have hm' : ((List.range 17).map
          (fun k : Nat => ((3 : Int),17-(k : Int),(3 : Int)))).length ≤
          n-(prefixPoints w).length := by
        simpa using Nat.le_of_not_gt hm
      rw [List.getElem?_append_right hm'] at he
      have hlow : n-(prefixPoints w).length-17 < lowPoints.length := by
        have hi := hn
        rw [returnPoints_sections_nat] at hi
        simp only [List.length_append,List.length_map,List.length_range] at hi
        omega
      simp only [List.length_map,List.length_range] at he
      rw [List.getElem?_eq_getElem hlow] at he
      have hly := low_y _ (List.getElem_mem hlow)
      rw [Option.some.inj he,hy] at hly
      cases w <;> norm_num [sourceStoreY] at hly

theorem below_index (w : Bool) (i : Fin (returnPoints false w).length)
    (hy : (returnPoint false w i).2.1=sourceStoreY w-1) :
    i.val = if w then 8 else 4 := by
  exact below_index_get w i.val (returnPoint false w i) i.isLt
    (List.getElem?_eq_getElem i.isLt) hy

theorem crossing_index (w : Bool) (i : Fin (returnPoints false w).length)
    (hc : crossesDown false w i=true) : i.val=if w then 7 else 3 := by
  have hh : (returnPoint false w i).2.1=sourceStoreY w ∧
      (successor false w i).2.1=sourceStoreY w-1 := by
    simpa only [crossesDown,decide_eq_true_eq] using hc
  by_cases hn : i.val+1<(returnPoints false w).length
  · have hn' : (returnPoint false w ⟨i.val+1,hn⟩).2.1=sourceStoreY w-1 := by
      simpa only [successor,dif_pos hn] using hh.2
    have hi := below_index w ⟨i.val+1,hn⟩ hn'
    change i.val+1=(if w then 8 else 4) at hi
    cases w <;> simp only [Bool.false_eq_true,if_false,if_true] at hi ⊢ <;> omega
  · have he : (1 : Int)=sourceStoreY w-1 := by
      simpa only [successor,dif_neg hn,Bool.false_eq_true,if_false] using hh.2
    cases w <;> norm_num [sourceStoreY] at he

/-- The final two raw points are kept explicit for the RETURN-to-LO seam. -/
def stemPoints (w : Bool) : List Pt :=
  prefixPoints w ++ (List.range 17).map (fun k => (3,17-(k : Int),3)) ++
    [(3,1,2),(3,1,1)]

def loFirst (s : State) (b : Bool) : PhysicalMove 3 Label :=
  (pos 5 1 0,
    tile2 xm (wrapped s (.north (.lo false (step s b).2 0)))
      xp (wrapped s (.north (.lo false (step s b).2 1))))

theorem crossing_has_next (w : Bool) (i : Fin (returnPoints false w).length)
    (hc : crossesDown false w i=true) : i.val+1<(returnPoints false w).length := by
  have hv := crossing_index w i hc
  cases w <;> simp [returnPoints,evenReturnPoints] at hv ⊢ <;> omega

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnSource

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry

open Tile.Construction.Family.OwnedFrame (turnJ)

end Tile.Construction.Prefix.EvenDoubleReturnReceivers

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.Transfer

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (wrapped)

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Family.ProbeTailOwnStrings (HeadIn)

/-- Output namespaces of the unchanged DOUBLE and RETURN source pieces. -/
inductive Port where
  | doubleEdge (i : Fin 29)
  | doubleOut
  | ret (i : Nat)
  | bridge (outgoing : Bool)
  | lo

def label (s : State) (b : Bool) : Port → Label
  | .doubleEdge i => .doubleEdge false s b i
  | .doubleOut => .doubleOut false s b
  | .ret i => wrapped s (.north (.returnPath (transition false s b) i))
  | .bridge outgoing => wrapped s (.north (.bridge (transition false s b) 1 outgoing))
  | .lo => wrapped s (.north (.lo false (step s b).2 0))

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.Transfer

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.NativeTailReturn

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station (wrapNative nativeReturnTile nativeLoTile returnSite firstGuideTile patchedGuidePiece forkTile)

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell family)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry

/-- Only the original unwrapped tail-return constructor is selected. -/
def tailKey : Label → Option (Bool × State × Bool)
  | .doubleOut p s b => some (p,s,b)
  | _ => none

def NoTail (t : PhysicalTile 3 Label) : Prop := ∀ d,(t d).bind tailKey=none

def TypedCase (s : State) (b : Bool) (t : PhysicalTile 3 Label) : Prop :=
  (∃ i : Fin 28,t=Tile.Construction.Prefix.EvenStation.doubleTile s b i) ∨
  (∃ (q0 : Position 3) (t0 : PhysicalTile 3 Label),
    (q0,t0) ∈ shiftedReturnPiece false s b ∧ t=nativeReturnTile false s b q0 t0) ∨ NoTail t

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.NativeTailReturn

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell doubleTile)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Family.OwnedFrame (turnJ)

end Tile.Construction.Prefix.EvenDoubleReturnReceivers

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station (wrapNative nativeReturnTile nativeLoTile firstGuideTile patchedGuidePiece forkTile)

open Tile.Construction.Prefix.EvenStation (reader native spellTile evenSpell family)

open Tile.Construction.Prefix.EvenRoute

/-- A path tag k denotes original returnPath(k+1). -/
inductive Port where
  | path (k : Nat)
  | bridge (out : Bool)
  deriving DecidableEq

def northKey : NorthPort → Option (Bool × State × Bool × Port)
  | .returnPath tr (k+1) => some (tr.parity,tr.current,tr.readBit,.path k)
  | .bridge tr 1 out => some (tr.parity,tr.current,tr.readBit,.bridge out)
  | _ => none

/-- Decode precisely the native label and its optional downDown layer. -/
def internalKey : Label → Option (Bool × State × Bool × Port)
  | .north n => northKey n
  | .downDown (.north n) => northKey n
  | _ => none

def internalLabel (s : State) (b : Bool) (k : Port) : Label :=
  let raw := match k with
    | .path n => Label.north (.returnPath (transition false s b) (n+1))
    | .bridge out => Label.north (.bridge (transition false s b) 1 out)
  if hasTail s then .downDown raw else raw

/-- Exact original occurrence before spelling, after the authentic native patch. -/
def ReturnOccurrence (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) : Prop :=
  ∃ t0 : PhysicalTile 3 Label, (q,t0) ∈ shiftedReturnPiece false s b ∧
    nativeReturnTile false s b q t0=t

def NoInternal (t : PhysicalTile 3 Label) : Prop :=
  ∀ d, (t d).bind internalKey=none

/-- The state range of an internal even-return key retains false parity. -/
def FromState (s : State) (b : Bool)
    (key : Option (Bool × State × Bool × Port)) : Prop :=
  key=none ∨ ∃ k,key=some (false,s,b,k)

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnFibre

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell family)

open Tile.Construction.Prefix.EvenRoute

open ReturnSource

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnFibre

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnLoFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station (wrapNative nativeReturnTile nativeLoTile firstGuideTile patchedGuidePiece forkTile)

open Tile.Construction.Prefix.EvenStation (reader native spellTile evenSpell family)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (wrapped)

def northLoKey : NorthPort → Option State
  | .lo false q 0 => some q
  | _ => none

/-- The first component records the authentic optional downDown layer. -/
def loKey : Label → Option (Bool × State)
  | .north n => (northLoKey n).map (fun q => (false,q))
  | .downDown (.north n) => (northLoKey n).map (fun q => (true,q))
  | _ => none

def queryLabel (s : State) (b : Bool) : Label :=
  wrapped s (.north (.lo false (step s b).2 0))

def loFirst (s : State) (b : Bool) : PhysicalMove 3 Label :=
  (pos 5 1 0,tile2 xm (queryLabel s b)
    xp (wrapped s (.north (.lo false (step s b).2 1))))

def NoLo (t : PhysicalTile 3 Label) : Prop := ∀ d,(t d).bind loKey=none

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnLoFibre

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnExit

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open ReturnSource

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (height wrapped)

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnExit

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Family.OwnedFrame (turnJ)

end Tile.Construction.Prefix.EvenDoubleReturnReceivers

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnOrdinary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (height wrapped)

open ReturnSource

def rise (w : Bool) : Nat := if w then 2 else 0

def point (w : Bool) (n : Nat) : Pt :=
  if n≤rise w then (3,sourceStoreY w+(n:Int),0)
  else if n≤rise w+3 then (3,18,(n:Int)-(rise w:Int))
  else if n≤rise w+20 then (3,21+(rise w:Int)-(n:Int),3)
  else if n≤rise w+23 then (3,1,(rise w:Int)+23-(n:Int))
  else (4,1,0)

def rawOut (w : Bool) (n : Nat) : Direction 3 :=
  if n<rise w then yp else if n<rise w+3 then zp
  else if n<rise w+20 then ym else if n<rise w+23 then zm else xp

def sourceInput (s : State) (b : Bool) (i : PathIndex s b) : Direction 3 :=
  if i.val=0 ∧ hasTail s=true then zm
  else toward (returnPoint false (step s b).1 i) (predecessor false (step s b).1 i)

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnOrdinary

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell family)

open Tile.Construction.Prefix.EvenRoute ReturnSource

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (wrapped)

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnFibre

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnEdges

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell family)

open Tile.Construction.Prefix.EvenRoute ReturnSource

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (wrapped)

inductive Edge (s : State) (b : Bool) where
  | ordinary (i : PathIndex s b)
      (hn : i.val+1<(returnPoints false (step s b).1).length)
      (hc : crossesDown false (step s b).1 i=false)
  | intoBridge (i : PathIndex s b) (hc : crossesDown false (step s b).1 i=true)
  | outOfBridge (i : PathIndex s b) (hc : crossesDown false (step s b).1 i=true)
  | toLo (i : PathIndex s b) (hl : i.val+1=(returnPoints false (step s b).1).length)

def current (s : State) (b : Bool) : Edge s b → PhysicalMove 3 Label
  | .ordinary i _ _ => pathMove s b i
  | .intoBridge i _ => pathMove s b i
  | .outOfBridge _ _ => bridgeMove s b
  | .toLo i _ => pathMove s b i

def next (s : State) (b : Bool) : Edge s b → PhysicalMove 3 Label
  | .ordinary i hn _ => pathMove s b ⟨i.val+1,hn⟩
  | .intoBridge _ _ => bridgeMove s b
  | .outOfBridge i hc => pathMove s b ⟨i.val+1,crossing_has_next _ i hc⟩
  | .toLo _ _ => loFirst s b

def out (s : State) (b : Bool) : Edge s b → Direction 3
  | .ordinary i _ _ =>
      toward (returnPoint false (step s b).1 i) (successor false (step s b).1 i)
  | .intoBridge _ _ => ym
  | .outOfBridge _ _ => ym
  | .toLo _ _ => xp

def port (s : State) (b : Bool) : Edge s b → Label
  | .ordinary i _ _ => ReturnFibre.internalLabel s b (.path i.val)
  | .intoBridge _ _ => ReturnFibre.internalLabel s b (.bridge false)
  | .outOfBridge _ _ => ReturnFibre.internalLabel s b (.bridge true)
  | .toLo _ _ => wrapped s (.north (.lo false (step s b).2 0))

def input (s : State) (b : Bool) : Edge s b → Direction 3
  | .ordinary i _ _ => ReturnOrdinary.sourceInput s b i
  | .intoBridge i _ => ReturnOrdinary.sourceInput s b i
  | .outOfBridge _ _ => yp
  | .toLo i _ => ReturnOrdinary.sourceInput s b i

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnEdges

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnChronology

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.EvenRoute ReturnSource ReturnEdges

/-- The role occupied by an authentic semantic source edge. -/
def currentRole (s : State) (b : Bool) : Edge s b → ReturnRole s b
  | .ordinary i _ _ => .path i
  | .intoBridge i _ => .path i
  | .outOfBridge _ _ => .bridge
  | .toLo i _ => .path i

/-- The next original RETURN role, or the original LO boundary at `none`. -/
def nextRole (s : State) (b : Bool) : Edge s b → Option (ReturnRole s b)
  | .ordinary i hn _ => some (.path ⟨i.val+1,hn⟩)
  | .intoBridge _ _ => some .bridge
  | .outOfBridge i hc => some (.path ⟨i.val+1,crossing_has_next _ i hc⟩)
  | .toLo _ _ => none

/-- A finite directed chain with its actual successor at the right boundary.
This auxiliary proposition does not change the source list or public premises. -/
def ChainTo {α : Type} (R : α → α → Prop) (stop : α) : List α → Prop
  | [] => True
  | a::xs => R a (xs.headD stop) ∧ ChainTo R stop xs

def RoleEdge (s : State) (b : Bool)
    (a c : Option (ReturnRole s b)) : Prop :=
  ∃ e : Edge s b,a=some (currentRole s b e) ∧ c=nextRole s b e

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnChronology

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnDirections

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute ReturnSource ReturnEdges

def roleInput (s : State) (b : Bool) : ReturnRole s b → Direction 3
  | .path i => ReturnOrdinary.sourceInput s b i
  | .bridge => yp

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnDirections

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute ReturnSource ReturnEdges

open Tile.Construction.Family.OwnedFrame (turnJ)

def returnTransferPort (s : State) (b : Bool) : Edge s b → Transfer.Port
  | .ordinary i _ _ => .ret (i.val+1)
  | .intoBridge _ _ => .bridge false
  | .outOfBridge _ _ => .bridge true
  | .toLo _ _ => .lo

end Tile.Construction.Prefix.EvenDoubleReturnReceivers


