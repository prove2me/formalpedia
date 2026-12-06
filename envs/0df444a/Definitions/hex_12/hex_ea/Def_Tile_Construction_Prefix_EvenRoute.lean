-- Prove2me | Definitions.hex_12.hex_ea.Def_Tile_Construction_Prefix_EvenRoute
-- name    : Tile_Construction_Prefix_EvenRoute
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:46:15.313997+00:00
-- url     : https://prove2.me/theorems/12eac374-3e60-4ea3-a87a-ea3e83cde210
-- title:
--   Tile.Construction.Prefix.EvenRoute
-- statement:
--   Even Q6SER station route: segments and the per-occurrence certificate interface.
--
--   Definition layer of module `Tile.Construction.Prefix.EvenRoute` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/EvenRoute.lean

import Definitions.hex_ed.hex_a1.Def_Tile_Construction_Prefix_Decrement_grp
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

namespace Tile.Construction.Prefix.EvenRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.StationShift Tile.Construction.Prefix.Tail

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Prefix.EvenStation

/-- The even station route of state `s` and read bit `b`. -/
abbrev route (s : State) (b : Bool) : List (PhysicalMove 3 String) :=
    Tile.Construction.Prefix.EvenStation.stationPiece s b

/-- The blank move returned past the end of a route. -/
def blank : PhysicalMove 3 String := (pos 0 0 0, fun _ => none)

/-- Occurrence `k` of the route (`blank` past the end). -/
def cell (s : State) (b : Bool) (k : ℕ) : PhysicalMove 3 String := (route s b).getD k blank

/-- Spelling a typed source list. -/
def spellMoves (l : List (Position 3 × PhysicalTile 3 Label)) : List (PhysicalMove 3 String) :=
  l.map fun (q, t) => (q, spellTile t)

/-- The nine source segments of an even station, in route order. -/
inductive Seg where
  | reader | store | double | ret | lo | marker | detour | guide | fork
  deriving DecidableEq

def readerRoles : List Tile.Construction.Prefix.PrefixStructuralReader.Role :=
  [.lu, .ln, .pb, .bl, .en, .branch, .branchBack, .branchLow]

/-- The spelled segment `X` of station `(s, b)`. -/
def seg (s : State) (b : Bool) : Seg → List (PhysicalMove 3 String)
  | .reader => spellMoves (readerRoles.map fun r => (readerPos b r, reader s b r))
  | .store => spellMoves ((shiftedStorePiece false s b).map
      (fun (q, t) => (q, nativeStoreTile false s b q t)))
  | .double => spellMoves (if hasTail s then doublePiece s b else [])
  | .ret => spellMoves ((shiftedReturnPiece false s b).map
      (fun (q, t) => (q, nativeReturnTile false s b q t)))
  | .lo => spellMoves ((shiftedLoTail false s b).map
      (fun (q, t) => (q, nativeLoTile false s b q t)))
  | .marker => spellMoves (if hasTail s then markerPiece false (step s b).2 else [])
  | .detour => if isTrigger s b then detourPiece else []
  | .guide => spellMoves (patchedGuidePiece false s b)
  | .fork => spellMoves [(pos 31 1 0, forkTile false s b)]

/-- The route is the concatenation of its nine segments. -/
theorem route_eq (s : State) (b : Bool) :
    route s b = seg s b .reader ++ seg s b .store ++ seg s b .double ++ seg s b .ret ++
      seg s b .lo ++ seg s b .marker ++ seg s b .detour ++ seg s b .guide ++ seg s b .fork := by
  show Tile.Construction.Prefix.EvenStation.stationPiece s b = _
  simp only [Tile.Construction.Prefix.EvenStation.stationPiece,
      Tile.Construction.Prefix.EvenStation.native, seg, readerRoles, spellMoves, List.map_append,
    List.append_assoc]
  try rfl

/-- The segments before `X`. -/
def before (s : State) (b : Bool) : Seg → List (PhysicalMove 3 String)
  | .reader => []
  | .store => seg s b .reader
  | .double => seg s b .reader ++ seg s b .store
  | .ret => seg s b .reader ++ seg s b .store ++ seg s b .double
  | .lo => seg s b .reader ++ seg s b .store ++ seg s b .double ++ seg s b .ret
  | .marker => seg s b .reader ++ seg s b .store ++ seg s b .double ++ seg s b .ret ++ seg s b .lo
  | .detour => seg s b .reader ++ seg s b .store ++ seg s b .double ++ seg s b .ret ++
      seg s b .lo ++ seg s b .marker
  | .guide => seg s b .reader ++ seg s b .store ++ seg s b .double ++ seg s b .ret ++
      seg s b .lo ++ seg s b .marker ++ seg s b .detour
  | .fork => seg s b .reader ++ seg s b .store ++ seg s b .double ++ seg s b .ret ++
      seg s b .lo ++ seg s b .marker ++ seg s b .detour ++ seg s b .guide

/-- The segments after `X`. -/
def after (s : State) (b : Bool) : Seg → List (PhysicalMove 3 String)
  | .reader => seg s b .store ++ seg s b .double ++ seg s b .ret ++ seg s b .lo ++
      seg s b .marker ++ seg s b .detour ++ seg s b .guide ++ seg s b .fork
  | .store => seg s b .double ++ seg s b .ret ++ seg s b .lo ++ seg s b .marker ++
      seg s b .detour ++ seg s b .guide ++ seg s b .fork
  | .double => seg s b .ret ++ seg s b .lo ++ seg s b .marker ++ seg s b .detour ++
      seg s b .guide ++ seg s b .fork
  | .ret => seg s b .lo ++ seg s b .marker ++ seg s b .detour ++ seg s b .guide ++ seg s b .fork
  | .lo => seg s b .marker ++ seg s b .detour ++ seg s b .guide ++ seg s b .fork
  | .marker => seg s b .detour ++ seg s b .guide ++ seg s b .fork
  | .detour => seg s b .guide ++ seg s b .fork
  | .guide => seg s b .fork
  | .fork => []

theorem route_split (s : State) (b : Bool) (X : Seg) :
    route s b = before s b X ++ seg s b X ++ after s b X := by
  rw [route_eq]
  cases X <;> simp only [before, after, List.append_assoc, List.nil_append, List.append_nil]

/-- The index of the first occurrence of segment `X`. -/
def segStart (s : State) (b : Bool) (X : Seg) : ℕ := (before s b X).length

theorem segStart_le (s : State) (b : Bool) (X : Seg) (i : ℕ) (hi : i < (seg s b X).length) :
    segStart s b X + i < (route s b).length := by
  rw [route_split s b X]
  simp only [List.length_append, segStart]
  omega

/-- The direction from occurrence `k` to occurrence `k + 1` (`xm` when not adjacent). -/
noncomputable def outDir (s : State) (b : Bool) (k : ℕ) : Direction 3 :=
  if h : ∃ d, nbr (cell s b k).1 d = (cell s b (k + 1)).1 then Classical.choose h else xm

/-- The designated input of occurrence `k`: `zm` at the LU, else the face opposite
the previous occurrence's output. -/
noncomputable def inDir (s : State) (b : Bool) : ℕ → Direction 3
  | 0 => zm
  | k + 1 => (outDir s b k).opposite

/-- The EN branch face not taken at read bit `b`. -/
def enOther (b : Bool) : Direction 3 := if b then ym else yp

/-- Occurrence `k + 1` is the `outDir` neighbour of occurrence `k`. -/
def Adjacent (s : State) (b : Bool) (k : ℕ) : Prop :=
  nbr (cell s b k).1 (outDir s b k) = (cell s b (k + 1)).1

/-- **Receiver uniqueness over the whole even station stock**: the output face of
occurrence `k` is nonblank, and a tile of `Tile.Construction.Prefix.EvenStation.family` carries that
label on the opposite face exactly when it is occurrence `k + 1`. -/
def OutFibre (s : State) (b : Bool) (k : ℕ) : Prop :=
  (cell s b k).2 (outDir s b k) ≠ none ∧
    ∀ x ∈ family.stock,
      (x (outDir s b k).opposite = (cell s b k).2 (outDir s b k) ↔ x = (cell s b (k + 1)).2)

/-- **Face support**: every nonblank face of occurrence `k` is its input, its output, or
(only at EN, `k = 4`) the other read bit's branch. -/
def Support (s : State) (b : Bool) (k : ℕ) : Prop :=
  ∀ d, (cell s b k).2 d ≠ none → d = inDir s b k ∨ d = outDir s b k ∨ (k = 4 ∧ d = enOther b)

/-- The three obligations of a non-terminal occurrence. -/
def StepOK (s : State) (b : Bool) (k : ℕ) : Prop := Adjacent s b k ∧ OutFibre s b k ∧ Support s b k

/-- Character lists of the two even-private detour ports. -/
def backwriteInC : List Char := ['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'R', '[', 'b', 'a', 'c', 'k', 'w', 'r', 'i', 't', 'e', ',', 'e', ',', 'i', 'n', ']']

def backwriteResumeC : List Char := ['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'R', '[', 'b', 'a', 'c', 'k', 'w', 'r', 'i', 't', 'e', ',', 'e', ',', 'r', 'e', 's', 'u', 'm', 'e', ']']

end Tile.Construction.Prefix.EvenRoute


