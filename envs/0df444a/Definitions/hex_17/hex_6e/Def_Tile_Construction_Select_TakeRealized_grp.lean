-- Prove2me | Definitions.hex_17.hex_6e.Def_Tile_Construction_Select_TakeRealized_grp
-- name    : Tile_Construction_Select_TakeRealized_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T22:25:43.375645+00:00
-- url     : https://prove2.me/theorems/176ed73f-a75e-4a3c-b120-38eea7c54d83
-- title:
--   Select.TakeRealized and 11 more modules
-- statement:
--   Definition layer of 12 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Select.PrefixNames`, `Tile.Construction.Select.OddElbowSource`, `Tile.Construction.Select.ReturnDispatchRegistration`, `Tile.Construction.Select.CrossSide`, `Tile.Construction.Select.Decoder`, `Tile.Construction.Select.PrefixGeometry`, `Tile.Construction.Select.SelectTable`, `Tile.Construction.Select.OddElbowSemantic`, `Tile.Construction.Select.PrefixEffect`, `Tile.Construction.Select.WordTrace`, `Tile.Construction.Select.PrefixLocal`, `Tile.Construction.Select.TakeRealized`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/PrefixNames.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/OddElbowSource.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/ReturnDispatchRegistration.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/CrossSide.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/Decoder.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/PrefixGeometry.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/SelectTable.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/OddElbowSemantic.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/PrefixEffect.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/WordTrace.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/PrefixLocal.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/TakeRealized.lean

import Definitions.hex_1d.hex_e7.Def_Tile_Construction_Select_Table
import Definitions.hex_a6.hex_ee.Def_Tile_Construction_Passes_Delay_TrvRouteExclusion_grp
import Definitions.hex_3c.hex_d9.Def_Tile_Construction_Family_Select_grp
import Init.Core
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Prelude
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.String.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Std.Data.String.ToNat
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Data.Char.Basic
import Init.Data.Nat.Lemmas
import Init.Data.String.Basic
import Init.Data.String.Decode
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
import Init.Data.String.Lemmas.Splits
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
import Init.System.IO
import Lean.Elab.DocString.Builtin
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Aesop.Search.Queue
import Batteries.Data.Fin.Lemmas
import Init.Classical
import Init.Control.Basic
import Init.Control.Id
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.BitVec.Basic
import Init.Data.Bool
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Cast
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
import Init.Data.Nat.Log2
import Init.Data.Nat.ToString
import Init.Data.Option.Basic
import Init.Data.Option.Lemmas
import Init.Data.Ord.Basic
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.Rat.Basic
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Data.String.Lemmas.StringOrder
import Init.Data.Sum.Basic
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
import Init.PropLemmas
import Init.SizeOf
import Init.Tactics
import Init.Util
import Init.WF
import Init.WFExtrinsicFix
import Lean
import Lean.Elab.Tactic
import Lean.Elab.Tactic.Omega
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.AbsoluteValue.Basic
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
import Mathlib.Computability.Partrec
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.SuccPred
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
import Mathlib.Data.Multiset.Fold
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Option.NAry
import Mathlib.Data.PNat.Notation
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rel
import Mathlib.Data.SProd
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Basic
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.ExistsUnique
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Nonempty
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
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Lex
import Mathlib.Order.Nat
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
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Result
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

-- source: Tile.Construction.Select.PrefixNames
section

set_option autoImplicit false

namespace Tile.Construction.Select.PrefixNames

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

open Tile.Construction.Family.SelectSpelling

/-- A lookup through an abstract positive order, including the exact five-entry
source prefix and the source array's out-of-range `none` behavior. -/
def nameFromPositive (positive : Array Nat) (s : Nat) : Option StateName :=
  if s < 5 then
    #[StateName.al,StateName.out,StateName.pa,StateName.sel,StateName.q 0][s]?
  else positive[s-5]?.map (fun k => StateName.q (k+1))

/-- The actual getter projects the original Nat array and constructs only
the requested positive-q source name. -/
def fastName (s : Nat) : Option StateName := nameFromPositive stationPositiveQOrder s

/-- The source edge test over two abstract optional names. This small
function keeps its congruence proof independent of any concrete array. -/
def takeFromNames (b bp : Bool) (a z : Option StateName) : Bool :=
  !b && bp && match a,z with
    | some s, some t => Tile.Construction.Select.PrefixEffect.semTakeB s t
    | _, _ => false

/-- The original four semantic pairs and read/write-bit conditions are
used unchanged; only their source-name getters differ computationally. -/
def fastNamedTakeB (s : Nat) (b bp : Bool) (t : Nat) : Bool :=
  takeFromNames b bp (fastName s) (fastName t)

end Tile.Construction.Select.PrefixNames



end

-- source: Tile.Construction.Select.OddElbowSource
section

set_option autoImplicit false

namespace Tile.Construction.Select.OddElbowSource

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select

attribute [local irreducible] Data.stock Data.rows

def saSlot (a : Slot) : Slot := (a.1, Tile.Construction.Passes.Cbp.Elbow.saKind a.2.1, a.2.2)

def elbowSlot (a b : Slot) : Slot :=
  (a.1 + pos 0 0 1, Tile.Construction.Passes.Cbp.Elbow.elbowKind a.2.1 b.2.1, b.2.2)

def sbSlot (b c : Slot) : Slot := (c.1, Tile.Construction.Passes.Cbp.Elbow.sbKind b.2.1 c.2.1,
    c.2.2)

end Tile.Construction.Select.OddElbowSource



end

-- source: Tile.Construction.Select.ReturnDispatchRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Select.TerminalReturnGeometry

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Checker.FiniteSingletonTrace (PhysicalMove PhysicalTile)

open Tile.Construction.Family.SelectKeyedRoute (Key Port Role sourceFaces spell launchSpell zm zp)

def terminalTile (side : Fin 4) (odd : Bool) (key : Key) : PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
    (GlueLift.liftTile (spell side odd key) (sourceFaces (.head 50)))

def launchLabel (side : Fin 4) (odd : Bool) (key : Key) : String :=
  Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
      (launchSpell side odd key)

def inputLabel (side : Fin 4) (odd : Bool) (key : Key) : String :=
  Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
      (spell side odd key (.headEdge 49))

end Tile.Construction.Select.TerminalReturnGeometry

set_option autoImplicit false

namespace Tile.Construction.Select.ReturnDispatchRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Family.SelectKeyedRoute (zm zp launchSpell)

open Tile.Construction.Select.TerminalReturnGeometry

noncomputable section

end

end Tile.Construction.Select.ReturnDispatchRegistration

set_option autoImplicit false

namespace Tile.Construction.Select.ReturnDispatchRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

noncomputable section

end

end Tile.Construction.Select.ReturnDispatchRegistration



end

-- source: Tile.Construction.Select.CrossSide
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.Select

open Tile.Construction.Family.SelectKeyedRoute (Key Port)

/-- `c43-r1-BF`. -/
def bfChars : List Char := ['c', '4', '3', '-', 'r', '1', '-', 'B', 'F']

/-- The framed keyed `FUP` and `LFT` launches of side `i`. -/
def launchSet (i : Fin 4) : List String :=
  [false, true].flatMap fun par => [Key.fup, Key.bterm].map fun key =>
    Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex i)
      (Tile.Construction.Family.SelectKeyedRoute.spell i par key .launch)

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Select.Decoder
section

set_option autoImplicit false

namespace Tile.Construction.Select.Decoder

open Tile.ATAM Tile.Construction.Select.Select

/-- The first `n` recursive calls skip their head because its three-slot
window does not match the store pattern.  The suffix is left unrestricted. -/
inductive SkipsStore : Nat → List Slot → Prop
  | zero (slots : List Slot) : SkipsStore 0 slots
  | step (a b c : Slot) (rest : List Slot) (n : Nat)
      (noMatch : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = false)
      (tail : SkipsStore n (b :: c :: rest)) :
      SkipsStore (n + 1) (a :: b :: c :: rest)

/-- The first eight source slots of every odd read-zero SELECT shape are
before the store triple.  Only the four source constructors and two written
bits are exposed; the remaining route is never scanned. -/
theorem odd_source_skips_commit_prefix (d : Fin 4) (bp : Bool) :
    SkipsStore 8 ((Tile.Construction.Family.Select.oddData d).slots false bp) := by
  fin_cases d <;> cases bp <;> repeat' apply SkipsStore.step
  all_goals first | rfl | exact SkipsStore.zero _

end Tile.Construction.Select.Decoder



end

-- source: Tile.Construction.Select.PrefixGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Select.PrefixGeometry

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Select.Select

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

def pref8 (d : Fin 4) : List Slot :=
  ((Tile.Construction.Family.Select.evenData d).slots false false).take 8

end

end Tile.Construction.Select.PrefixGeometry



end

-- source: Tile.Construction.Select.SelectTable
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

/-- The `(bit, act)` driver symbols of a word read from the SELECT state `q`,
in the physical encoding `encF`: every bit of a symbol carries the act
scheduled for the current ordinal. -/
def actBitsF (acts : ℕ → Act) : SState → List Sym → List (Bool × Bool)
  | _, [] => []
  | q, s :: w => (encF s).map (fun b => (b, isTake (acts q.ord))) ++
      match selectStep acts q s with
      | some r => actBitsF acts r.2 w
      | none => []

/-- A SELECT code table on the BF table: (phase, signature) ↦ table state. -/
abbrev SelCode := List ((Ph × (Bool × Bool × Bool × Bool)) × ℕ)

namespace Data

variable (D : Data)

/-- The SELECT symbol check at one code: every symbol of the alphabet the
grammar accepts, under either act that `selectStep` accepts, is scanned to the
code of the next (phase, signature), writing the encoding of the output. -/
def selRowB (ct : SelCode) (x : (Ph × (Bool × Bool × Bool × Bool)) × ℕ) : Bool :=
  selAlphabetF.all fun s => [Act.skip, Act.take].all fun a =>
    decide (phStep x.1.1 s = phBad) ||
    match selectStep (fun _ => a) (canon x.1.2) s with
    | none => true
    | some r => match lookupCode ct (phStep x.1.1 s, sig r.2) with
      | none => false
      | some c' => D.tableScan x.2 ((encF s).map fun b => (b, isTake a)) == (c', encF r.1)

/-- **The SELECT symbol check** at every code. -/
def selStepCheckB (ct : SelCode) : Bool := ct.all (D.selRowB ct)

/-- **The SELECT end check**: at `E`, under either act, the table writes `E`
and reaches the ALIGN reset key in the final phase with something taken, and
no live key otherwise. -/
def selEndCheckB (ct : SelCode) (kAlign : ℕ) : Bool :=
  ct.all fun x => [false, true].all fun a =>
    (D.tableScan x.2 ((encF Sym.E).map fun b => (b, a))).2 == encF Sym.E &&
    (if decide (x.1.1 = phFin) && x.1.2.2.2.2 then
      D.keyOf (D.tableScan x.2 ((encF Sym.E).map fun b => (b, a))).1 == kAlign
    else !(D.liveKeys.contains (D.keyOf (D.tableScan x.2 ((encF Sym.E).map fun b => (b, a))).1)))

/-- **The SELECT header check**: the start state reads the header bit `1`,
writes it, and reaches the code of (initial phase, initial signature). -/
def selHeaderCheckB (ct : SelCode) (start : ℕ) : Bool :=
  (D.pick start true false).1 && lookupCode ct (ph0, sig q0) == some (D.pick start true false).2

variable {D}

end Data

section SelectFast

open Tile.Checker.IndexTree

open Tile.Construction.Select.TraceTable (Rec recTree TreeOK keyT keyT_eq)

/-- `Data.selRowB` with the table read from the record tree and the code found by binary
search. -/
def selRowF (t : T Rec) (cT : T ((Ph × (Bool × Bool × Bool × Bool)) × ℕ))
    (x : (Ph × (Bool × Bool × Bool × Bool)) × ℕ) : Bool :=
  selAlphabetF.all fun s => [Act.skip, Act.take].all fun a =>
    decide (phStep x.1.1 s = phBad) ||
    match selectStep (fun _ => a) (canon x.1.2) s with
    | none => true
    | some r => match codeLookup selKeyCode cT (phStep x.1.1 s, sig r.2) with
      | none => false
      | some c' => tableScanT t x.2 ((encF s).map fun b => (b, isTake a)) == (c', encF r.1)

/-- `Data.selEndCheckB` over the record tree. -/
def selEndCheckT (t : T Rec) (live : List ℕ) (ct : SelCode) (kAlign : ℕ) : Bool :=
  ct.all fun x => [false, true].all fun a =>
    (tableScanT t x.2 ((encF Sym.E).map fun b => (b, a))).2 == encF Sym.E &&
    (if decide (x.1.1 = phFin) && x.1.2.2.2.2 then
      keyT t (tableScanT t x.2 ((encF Sym.E).map fun b => (b, a))).1 == kAlign
    else !(live.contains (keyT t (tableScanT t x.2 ((encF Sym.E).map fun b => (b, a))).1)))

namespace Data

variable (D : Data) (hT : TreeOK D)

include hT

/-- **The SELECT end check is its tree form.** -/
theorem selEndCheckB_eq_tree (ct : SelCode) (kAlign : ℕ) :
    selEndCheckT (recTree D) D.liveKeys ct kAlign = D.selEndCheckB ct kAlign := by
  have hk : keyT (recTree D) = D.keyOf := funext (keyT_eq D hT)
  unfold selEndCheckT
  rw [Data.tableScan_eq_tree D hT, hk]
  all_goals rfl

end Data

end SelectFast

/-- **A certified SELECT table**: a certified BF table (`BFTable`) together
with a SELECT start state and a SELECT code table that passes the symbol, end
and header checks of the (side-independent) SELECT automaton `selectStep`
against the base table's data.  Every field beyond `base` is a closed kernel
fact about generated data (`gen_round5_bf_side_lean.py`'s `selCode`, checked
here against `Tile.Construction.Select.SelectTable`'s `Data.selStepCheckB` /
`selEndCheckB` / `selHeaderCheckB`). -/
structure BFSelectTable where
  /-- the certified BF table (ALIGN/PACE record; its `keyALIGN` is the SELECT
  reset key) -/
  base : BFTable
  /-- the SELECT start state -/
  selStart : ℕ
  /-- the generated SELECT code table -/
  selCode : SelCode
  sel_scan : base.data.selStepCheckB selCode = true
  sel_end : base.data.selEndCheckB selCode base.keyALIGN = true
  sel_header : base.data.selHeaderCheckB selCode selStart = true
  sel_start : selStart < base.data.n

namespace BFSelectTable

variable (T : BFSelectTable)

/-- The SELECT start state, as a station index. -/
def selS : Fin T.base.data.n := ⟨T.selStart, T.sel_start⟩

end BFSelectTable

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.OddElbowSemantic
section

set_option autoImplicit false

namespace Tile.Construction.Select.OddElbowSemantic

open Tile.ATAM Tile.Construction.Select.Select

open Tile.Checker.CBPDescriptor

open Tile.Construction.Select.Decoder

/-- SA-to-SA2 is a semantic role determined by both source bits. -/
def firstStoreRole : Bool → Bool → StoreRole true
  | false, false => .o_r0_w0_sa_sa2
  | false, true => .o_r0_w1_sa_sa2
  | true, false => .o_r1_w0_sa_sa2
  | true, true => .o_r1_w1_sa_sa2

/-- The read-one source has the same eight-window boundary, although its
choice slot occurs earlier. Read-zero reuses the existing source theorem. -/
theorem odd_source_skips_first_store (d : Fin 4) (b bp : Bool) :
    SkipsStore 8 ((Tile.Construction.Family.Select.oddData d).slots b bp) := by
  cases b
  · exact odd_source_skips_commit_prefix d bp
  · fin_cases d <;> cases bp <;> repeat' apply SkipsStore.step
    all_goals first | rfl | exact SkipsStore.zero _

/-- Actual source slots 8, 9 and 10 form the first store triple. Only
those constructors and their prefix are projected; the tail stays opaque. -/
theorem odd_first_store_source (d : Fin 4) (b bp : Bool) :
    ∃ a b' c : Slot, ∃ rest : List Slot,
      ((Tile.Construction.Family.Select.oddData d).slots b bp).drop 8 = a :: b' :: c :: rest ∧
      Tile.Construction.Passes.Cbp.Elbow.storeMatch a b' c = true ∧
      a.2.1.fxm = some ((firstStoreRole b bp).classIndex, [Sel.s, Sel.t]) := by
  fin_cases d <;> cases b <;> cases bp
  all_goals exact ⟨_, _, _, _, rfl, rfl, rfl⟩

end Tile.Construction.Select.OddElbowSemantic



end

-- source: Tile.Construction.Select.PrefixEffect
section

set_option autoImplicit false

namespace Tile.Construction.Select.PrefixEffect

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SelectionAutomaton (Act)

theorem OutputPath.length {D : Data} {s t : Nat} {input out : List Bool}
    (h : OutputPath D s input out t) : out.length = input.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ _ _ _ _ _ _ ih => simpa only [List.length_cons] using congrArg Nat.succ ih

/-- The expected event is computed from the semantic source, mark and action,
independently of both the written bit and the installed state names. -/
def semanticTake (g : Bool × Bool × Bool × Bool) (s : Sym) (a : Act) : Bool :=
  g.2.1 && !g.2.2.2 && match s with
    | .flag .y _ _ | .flag .f _ _ => isTake a
    | _ => false

/-- The fifth bit carries TAKE; all other bits carry a plain event. -/
def expectedEvents (g : Bool × Bool × Bool × Bool) (s : Sym) (a : Act)
    (k : Nat) : List Bool :=
  (List.range k).map fun n => decide (n = 4) && semanticTake g s a

/-- Actual installed histories retain each edge's named annotation. -/
inductive EffectPath (D : Data) (edge : Nat → Bool → Bool → Nat → Bool) :
    Nat → List Bool → List Bool → List Bool → Nat → Prop
  | nil (s : Nat) : EffectPath D edge s [] [] [] s
  | cons (s : Nat) (b : Bool) (bs out events : List Bool) (t : Nat) (r : Row)
      (hr : r ∈ D.rows) (hs : r.s = s) (hb : r.b = b)
      (hk : 4 ≤ D.keyOf s) (h : EffectPath D edge r.t bs out events t) :
      EffectPath D edge s (b :: bs) (r.bp :: out) (edge s b r.bp r.t :: events) t

/-- One product-frontier entry preserves the state and both entire histories. -/
structure Cut where
  state : Nat
  output : List Bool
  events : List Bool
  deriving DecidableEq

/-- Only source indices with an actual non-live state may be left. -/
def activeT (D : Data) (tree : Tile.Checker.IndexTree.T Tile.Construction.Select.TraceTable.Rec)
    (s : Nat) : Bool :=
  decide (s < D.n) && decide (4 ≤ Tile.Construction.Select.TraceTable.keyT tree s)

/-- Exact local source contract: arbitrary actual histories are explained,
and every legal action is realized, preserving output and all event bits. -/
structure PrefixEffectFact (D : Data) (ct : SelCode) (start : Nat) : Prop where
  header_reverse : ∀ t out events, EffectPath D namedTakeB start [true] out events t →
    out = [true] ∧ events = [false] ∧ lookupCode ct (ph0,sig Data.q0) = some t
  header_forward : ∃ t, EffectPath D namedTakeB start [true] [true] [false] t ∧
    lookupCode ct (ph0,sig Data.q0) = some t
  terminal_reverse : ∀ x ∈ ct, x.1.1 = phFin → ∀ k, k ≤ (encF Sym.E).length →
    ∀ t out events, EffectPath D namedTakeB x.2 ((encF Sym.E).take k) out events t →
      out = (encF Sym.E).take k ∧ events = List.replicate k false
  terminal_forward : ∀ x ∈ ct, x.1.1 = phFin → ∀ k, k ≤ (encF Sym.E).length →
    ∃ t, EffectPath D namedTakeB x.2 ((encF Sym.E).take k) ((encF Sym.E).take k)
      (List.replicate k false) t
  reverse : ∀ x ∈ ct, ∀ s ∈ selAlphabetF, phStep x.1.1 s ≠ phBad →
    ∀ k, k ≤ (encF s).length → ∀ t out events,
      EffectPath D namedTakeB x.2 ((encF s).take k) out events t →
      ∃ a s' q', selectStep (fun _ => a) (canon x.1.2) s = some (s',q') ∧
        out = (encF s').take k ∧ events = expectedEvents x.1.2 s a k ∧
        (k = (encF s).length → lookupCode ct (phStep x.1.1 s,sig q') = some t)
  forward : ∀ x ∈ ct, ∀ s ∈ selAlphabetF, phStep x.1.1 s ≠ phBad →
    ∀ k, k ≤ (encF s).length → ∀ a s' q',
      selectStep (fun _ => a) (canon x.1.2) s = some (s',q') →
      ∃ t, EffectPath D namedTakeB x.2 ((encF s).take k) ((encF s').take k)
        (expectedEvents x.1.2 s a k) t ∧
        (k = (encF s).length → lookupCode ct (phStep x.1.1 s,sig q') = some t)

end Tile.Construction.Select.PrefixEffect



end

-- source: Tile.Construction.Select.WordTrace
section

set_option autoImplicit false

namespace Tile.Construction.Select.WordTrace

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.Select (Row Data encF selAlphabetF SelCode lookupCode Ph phStep phBad ph0 PhRun BFSelectTable rowF render_eq_rowF render_phRun Framed)

/-- An option path of the table along a bit list, never leaving a live state. -/
inductive OptPath (D : Data) : ℕ → List Bool → ℕ → Prop
  | nil (s : ℕ) : OptPath D s [] s
  | cons (s : ℕ) (b : Bool) (bs : List Bool) (t : ℕ) (r : Row) (hr : r ∈ D.rows) (hs : r.s = s)
      (hb : r.b = b) (hk : 4 ≤ D.keyOf s) (h : OptPath D r.t bs t) : OptPath D s (b :: bs) t

/-- **The per-table SELECT trace fact** (see the module docstring). -/
structure SelTraceFact (T : BFSelectTable) : Prop where
  header : ∀ t, OptPath T.base.data T.selStart [true] t →
    ∃ x ∈ T.selCode, x.1.1 = ph0 ∧ x.2 = t
  codes : ∀ x ∈ T.selCode, 4 ≤ T.base.data.keyOf x.2
  scan : ∀ x ∈ T.selCode, ∀ s ∈ selAlphabetF, phStep x.1.1 s ≠ phBad →
    ∀ (k : ℕ) (t : ℕ), k ≤ (encF s).length → OptPath T.base.data x.2 ((encF s).take k) t →
      (1 ≤ k → 4 ≤ T.base.data.keyOf t) ∧
      (k = (encF s).length → ∃ y ∈ T.selCode, y.1.1 = phStep x.1.1 s ∧ y.2 = t)
  final : ∀ x ∈ T.selCode, ∀ (k t : ℕ), 1 ≤ k → k < (encF Sym.E).length →
    OptPath T.base.data x.2 ((encF Sym.E).take k) t → 4 ≤ T.base.data.keyOf t
  start : 4 ≤ T.base.data.keyOf T.selStart

variable {T : BFSelectTable}

section Native

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (d : Fin 4)
  (EvenBlock : Position 3 → Prop) (wd : Position 3 → List Bool)

end Native

end Tile.Construction.Select.WordTrace



end

-- source: Tile.Construction.Select.PrefixLocal
section

set_option autoImplicit false

namespace Tile.Construction.Select.PrefixLocal

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SelectionAutomaton (Act)

open Tile.Construction.Select.PrefixEffect

/-- A fixed semantic specification, shared by every node at one bit depth. -/
structure Plan where
  output : List Bool
  events : List Bool
  finish : Nat → Bool

abbrev Plans := Bool → Option Plan

abbrev Node := Nat × Bool × Bool

def enabled (n : Node) (a : Bool) : Bool := if a then n.2.2 else n.2.1

def nonempty (n : Node) : Bool := n.2.1 || n.2.2

def tailPlan (p : Plan) : Plan := ⟨p.output.tail,p.events.tail,p.finish⟩

def tails (ps : Plans) : Plans := fun a => (ps a).map tailPlan

def guardB (ps : Plans) (n : Node) : Bool := nonempty n &&
  [false,true].all (fun a => !enabled n a || (ps a).isSome)

def endB (ps : Plans) (n : Node) : Bool :=
  [false,true].all fun a => !enabled n a ||
    match ps a with | none => false | some p => p.finish n.1

/-- Compare one actual edge with one fixed semantic action. The finish
condition is applied on the last bit, allowing the other class to disappear. -/
def bitMatches (ps : Plans) (edge : Nat → Bool → Bool → Nat → Bool)
    (last : Bool) (s : Nat) (b : Bool) (o : Bool × Nat) (a : Bool) : Bool :=
  match ps a with
  | none => false
  | some p => decide (p.output.head? = some o.1) &&
      decide (p.events.head? = some (edge s b o.1 o.2)) && (!last || p.finish o.2)

def next (ps : Plans) (edge : Nat → Bool → Bool → Nat → Bool)
    (last : Bool) (n : Node) (b : Bool) (o : Bool × Nat) : Node :=
  ⟨o.2,n.2.1 && bitMatches ps edge last n.1 b o false,
    n.2.2 && bitMatches ps edge last n.1 b o true⟩

/-- Reverse coverage checks every option; forward coverage checks each
surviving action separately, using the same local comparison. -/
def localB (opts : Nat → Bool → List (Bool × Nat)) (active : Nat → Bool)
    (ps : Plans) (edge : Nat → Bool → Bool → Nat → Bool)
    (last : Bool) (b : Bool) (n : Node) : Bool :=
  active n.1 && (opts n.1 b).all (fun o => nonempty (next ps edge last n b o)) &&
    [false,true].all (fun a => !enabled n a ||
      (opts n.1 b).any (fun o => bitMatches ps edge last n.1 b o a))

/-- Equal numeric states are merged only when both action-class bits agree. -/
def nextLevel (opts : Nat → Bool → List (Bool × Nat)) (ps : Plans)
    (edge : Nat → Bool → Bool → Nat → Bool) (last : Bool) (b : Bool)
    (nodes : List Node) : List Node :=
  (nodes.flatMap fun n => (opts n.1 b).map (next ps edge last n b)).eraseDups

/-- One structural pass over the actual encoded input. -/
def runCheck (opts : Nat → Bool → List (Bool × Nat)) (active : Nat → Bool)
    (edge : Nat → Bool → Bool → Nat → Bool) : Plans → List Bool → List Node → Bool
  | ps, [], nodes => nodes.all (guardB ps) && nodes.all (endB ps)
  | ps, b :: bs, nodes => nodes.all (guardB ps) &&
      (nodes.all (localB opts active ps edge bs.isEmpty b) &&
       runCheck opts active edge (tails ps) bs (nextLevel opts ps edge bs.isEmpty b nodes))

def initial (ps : Plans) (s : Nat) : Node := ⟨s,(ps false).isSome,(ps true).isSome⟩

def checkPlans (opts : Nat → Bool → List (Bool × Nat)) (active : Nat → Bool)
    (edge : Nat → Bool → Bool → Nat → Bool) (ps : Plans) (s : Nat) (input : List Bool) : Bool :=
  runCheck opts active edge ps input [initial ps s]

/-- A single node's proof invariant remembers complete histories while its
checked representation retains only the numeric state and action mask. -/
structure NodeFact (D : Data) (edge : Nat → Bool → Bool → Nat → Bool)
    (ps : Plans) (n : Node) (input : List Bool) : Prop where
  reverse : ∀ k, k ≤ input.length → ∀ t out events,
    EffectPath D edge n.1 (input.take k) out events t →
    ∃ a p, enabled n a = true ∧ ps a = some p ∧ out = p.output.take k ∧
      events = p.events.take k ∧ (k = input.length → p.finish t = true)
  forward : ∀ a p, enabled n a = true → ps a = some p →
    ∀ k, k ≤ input.length → ∃ t,
      EffectPath D edge n.1 (input.take k) (p.output.take k) (p.events.take k) t ∧
      (k = input.length → p.finish t = true)

/-- Boolean action classes are exactly the existing two semantic actions. -/
def action (a : Bool) : Act := if a then .take else .skip

def singletonPlans (p : Plan) : Plans := fun a => if a then none else some p

def headerPlan (ct : SelCode) : Plan :=
  ⟨[true],[false],fun t => decide (lookupCode ct (ph0,sig Data.q0) = some t)⟩

def terminalPlan : Plan :=
  ⟨encF Sym.E,List.replicate (encF Sym.E).length false,fun _ => true⟩

def bodyPlans (ct : SelCode) (x : (Ph × (Bool × Bool × Bool × Bool)) × Nat) (s : Sym) : Plans :=
  fun a => (selectStep (fun _ => action a) (canon x.1.2) s).map fun r =>
    ⟨encF r.1,expectedEvents x.1.2 s (action a) (encF s).length,
      fun t => decide (lookupCode ct (phStep x.1.1 s,sig r.2) = some t)⟩

/-- One whole local check, shared without table-specific algorithm changes. -/
def prefixLocalCheck (D : Data) (ct : SelCode) (start : Nat) : Bool :=
  let tree := Tile.Construction.Select.TraceTable.recTree D
  let opts := Tile.Construction.Select.TraceTable.optsT tree
  let active := activeT D tree
  (checkPlans opts active namedTakeB (singletonPlans (headerPlan ct)) start [true] &&
    ct.all (fun x => selAlphabetF.all fun s => decide (phStep x.1.1 s = phBad) ||
      checkPlans opts active namedTakeB (bodyPlans ct x s) x.2 (encF s))) &&
    ct.all (fun x => decide (x.1.1 ≠ phFin) ||
      checkPlans opts active namedTakeB (singletonPlans terminalPlan) x.2 (encF Sym.E))

end Tile.Construction.Select.PrefixLocal



end

-- source: Tile.Construction.Select.TakeRealized
section

set_option autoImplicit false

namespace Tile.Construction.Select.TakeRealized

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (Mark bindingSet tileAt)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.Select

open Tile.Construction.Select.PrefixEffect

noncomputable section

/-- A legal semantic SELECT run, each symbol with its own action, retaining the encoded
output and the expected event vector. -/
inductive FRun : SState → List Sym → List Bool → List Bool → SState → Prop
  | nil (q : SState) : FRun q [] [] [] q
  | cons (q : SState) (s : Sym) (rest : List Sym) (a : Act) (s' : Sym) (q₁ : SState)
      (out events : List Bool) (q₂ : SState)
      (step : selectStep (fun _ => a) q s = some (s', q₁))
      (tail : FRun q₁ rest out events q₂) :
      FRun q (s :: rest) (encF s' ++ out) (expectedEvents (sig q) s a (encF s).length ++ events) q₂

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

end

end Tile.Construction.Select.TakeRealized



end


