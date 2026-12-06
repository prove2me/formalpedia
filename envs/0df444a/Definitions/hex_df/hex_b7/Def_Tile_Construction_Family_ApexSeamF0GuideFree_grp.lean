-- Prove2me | Definitions.hex_df.hex_b7.Def_Tile_Construction_Family_ApexSeamF0GuideFree_grp
-- name    : Tile_Construction_Family_ApexSeamF0GuideFree_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T21:04:41.480778+00:00
-- url     : https://prove2.me/theorems/dfb76769-45c3-459b-b39b-8e4fd4e5d02c
-- title:
--   Family.ApexSeamF0GuideFree and 25 more modules
-- statement:
--   Definition layer of 26 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Family.OwnedFamHeads`, `Tile.Construction.Family.DecimalOrderWeight`, `Tile.Construction.Family.GateFibre`, `Tile.Construction.Family.OwnedFrame`, `Tile.Construction.Family.OwnedSpellInjFree`, `Tile.Construction.Family.OwnedSplit`, `Tile.Construction.Family.DecimalNames`, `Tile.Construction.Family.OwnedSpellInjNoAt`, `Tile.Construction.Family.OwnedFamRet`, `Tile.Construction.Family.FirstLNReceiver`, `Tile.Construction.Family.FRootTrv`, `Tile.Construction.Family.FRootTdn`, `Tile.Construction.Family.LabelOwnershipCore`, `Tile.Construction.Family.OwnedSpellInjChars`, `Tile.Construction.Family.OwnedSpellInjFields`, `Tile.Construction.Family.OwnedFamOddHeads`, `Tile.Construction.Family.FRootTdm`, `Tile.Construction.Family.EdgeFree`, `Tile.Construction.Family.FNsFrameZero`, `Tile.Construction.Family.OwnedFrameTurn`, `Tile.Construction.Family.FLaunchFree`, `Tile.Construction.Family.OwnedSpellInjNorth`, `Tile.Construction.Family.OwnedSpellInj`, `Tile.Construction.Family.ProbeTailOwnForeign`, `Tile.Construction.Family.SeedTdn12Runtime`, `Tile.Construction.Family.ApexSeamF0GuideFree`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/OwnedFamHeads.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/DecimalOrderWeight.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/GateFibre.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/OwnedFrame.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/OwnedSpellInjFree.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/OwnedSplit.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/DecimalNames.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/OwnedSpellInjNoAt.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/OwnedFamRet.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/FirstLNReceiver.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/FRootTrv.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/FRootTdn.lean and 14 more modules

import Definitions.hex_5b.hex_34.Def_Tile_Construction_Passes_Lift_Lft1Shear
import Definitions.hex_fe.hex_67.Def_Tile_Construction_FrameZero_ReaderDrop_grp
import Definitions.hex_c4.hex_97.Def_Tile_Construction_Prefix_ReaderTriggerWord_grp
import Definitions.hex_b7.hex_a0.Def_Tile_Construction_Family_FRootStems
import Definitions.hex_26.hex_73.Def_Tile_Construction_Family_SelectKeyedRoute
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
import Init.Data.Option.Basic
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
import Mathlib
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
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
import Lean.Elab.Tactic
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Lean.Elab.Tactic.Omega

-- source: Tile.Construction.Family.OwnedFamHeads
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamHeads

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- The two literal stems of the seam label. -/
def seamStems : List String :=
  ["c43-r1-reset-start[o,terminal]", "c43-r1-reset-start[e,terminal]"]

variable {La : Type} [DecidableEq La]

/-- **The fine head set of the odd typed Q6SER station labels.**  One head per constructor of
`Tile.Construction.Prefix.Spelling.labelSpell` at parity `o` (`z9-down[z9-down[` for the recursive
`downDown` wrapper, which no catalogue family of this module group spells). -/
def HOdd : List String :=
  [ "c43-r1-north[north17[base,lo[o,o:kQ6SER.",
    "c43-r1-north[north17[base,ln[o,o:kQ6SER.",
    "c43-r1-north[north17[base,bi[o,o:kQ6SER.",
    "c43-r1-north[north17[base,cp[o,o:kQ6SER.",
    "c43-r1-north[north17[base,branch[o,o:kQ6SER.",
    "c43-r1-north[north17[base,q[o,o:kQ6SER.",
    "c43-r1-north[north17[base,d[o,o:kQ6SER.",
    "c43-r1-north[north17[base,sa[o,o:kQ6SER.",
    "c43-r1-north[north17[base,store[o,o:kQ6SER.",
    "c43-r1-north[north17[base,np[o,o:kQ6SER.",
    "c43-r1-north[north17[base,even-jog[o,o:kQ6SER.",
    "c43-r1-north[north17[base,even-drop[o,o:kQ6SER.",
    "c43-r1-north[north17[base,odd-repair[o,o:kQ6SER.",
    "c43-r1-north[north17[base,return[o,o:kQ6SER.",
    "c43-r1-north[north17[bridge,o,o:kQ6SER.",
    "z9-down[z9-down[",
    "c43-r1-Q6SER[entry-route]",
    "c43-r1-guide-in[o,Q6SER.",
    "c43-r1-edge[guide,o,Q6SER.",
    "c43-r1-guide-fork[o,Q6SER.",
    "c43-r1-reset-start[o,Q6SER-complete]",
    "c43-r1-reset-start[o,dormant-Q6SER.",
    "c43-r1-Q6SER-double-in[o,Q6SER.",
    "c43-r1-Q6SER-double-out[o,Q6SER.",
    "c43-r1-edge[Q6SER,double-store,o,Q6SER.",
    "c43-r1-Q6SEAL-mark[c43-r1-guide-in[o,Q6SER.",
    "c43-r1-edge[Q6SEAL,mark,c43-r1-guide-in[o,Q6SER.",
    "c43-r1-Q6SER[backwrite,o,",
    "c43-r1-edge[Q6SER,backwrite,o," ]

end Tile.Construction.Family.OwnedFamHeads



end

-- source: Tile.Construction.Family.DecimalOrderWeight
section

set_option autoImplicit false

namespace Tile.Construction.Family.DecimalOrderWeight

/-- `rsum g k = g 0 + ⋯ + g (k - 1)`. -/
def rsum (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => rsum g k + g k

/-- The weight of the numbers below `min x (N + 1)`. -/
def prefixW (f : Nat → Nat) (N x : Nat) : Nat := rsum f (min x (N + 1))

/-- The weighted count of a list. -/
def wcount (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | m :: l => f m + wcount f l

section Order

variable (F : Nat → Nat → Nat → List Nat)

end Order

/-- Weight `1` off the list `us`, `0` on it. -/
def gapW (us : List Nat) (m : Nat) : Nat := if (!us.contains m) = true then 1 else 0

end Tile.Construction.Family.DecimalOrderWeight



end

-- source: Tile.Construction.Family.GateFibre
section

set_option autoImplicit false

namespace Tile.Construction.Family.GateFibre

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

/-- The fixed head of every side-gate input label. -/
def G : String := "c43-r1-ret[D,gate]#side"

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

end Fan

end Tile.Construction.Family.GateFibre



end

-- source: Tile.Construction.Family.OwnedFrame
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFrame

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

section Step

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

end Step

section Frames

open Tile.Construction.Frames.Frozen

/-- The characters strictly before the first frame delimiter. -/
def framePrefix (x : String) : List Char :=
  x.toList.takeWhile (fun c => decide (c ≠ '@'))

end Frames

end Tile.Construction.Family.OwnedFrame



end

-- source: Tile.Construction.Family.OwnedSpellInjFree
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSpellInjFree

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

/-- A field character: not a field separator `,`, not a closing bracket, not the frame
delimiter `@`. -/
def fldB (c : Char) : Bool := c != ',' && c != ']' && c != '@'

/-- A character list made of field characters. -/
def Free (a : List Char) : Prop := ∀ c ∈ a, fldB c = true

end Tile.Construction.Family.OwnedSpellInjFree



end

-- source: Tile.Construction.Family.OwnedSplit
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSplit

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

/-- The head of the launch port `lo o head n`. -/
def loH : String := "c43-r1-north[north17[base,lo[o,o:kQ6SER.HEAD,"

/-- The head of the reader port `ln o head 0`. -/
def ln0H : String := "c43-r1-north[north17[base,ln[o,o:kQ6SER.HEAD,0"

/-- The heads of every other fine odd station label. -/
def Hrest : List String :=
  ["c43-r1-north[north17[base,bi[o,o:kQ6SER.",
   "c43-r1-north[north17[base,cp[o,o:kQ6SER.",
   "c43-r1-north[north17[base,branch[o,o:kQ6SER.",
   "c43-r1-north[north17[base,q[o,o:kQ6SER.",
   "c43-r1-north[north17[base,d[o,o:kQ6SER.",
   "c43-r1-north[north17[base,sa[o,o:kQ6SER.",
   "c43-r1-north[north17[base,store[o,o:kQ6SER.",
   "c43-r1-north[north17[base,np[o,o:kQ6SER.",
   "c43-r1-north[north17[base,even-jog[o,o:kQ6SER.",
   "c43-r1-north[north17[base,even-drop[o,o:kQ6SER.",
   "c43-r1-north[north17[base,odd-repair[o,o:kQ6SER.",
   "c43-r1-north[north17[base,return[o,o:kQ6SER.",
   "c43-r1-north[north17[bridge,o,o:kQ6SER.",
   "c43-r1-north[north17[base,lo[o,o:kQ6SER.B",
   "c43-r1-north[north17[base,lo[o,o:kQ6SER.D",
   "c43-r1-north[north17[base,lo[o,o:kQ6SER.M",
   "c43-r1-north[north17[base,lo[o,o:kQ6SER.A",
   "c43-r1-north[north17[base,lo[o,o:kQ6SER.P",
   "c43-r1-north[north17[base,lo[o,o:kQ6SER.E",
   "c43-r1-north[north17[base,ln[o,o:kQ6SER.B",
   "c43-r1-north[north17[base,ln[o,o:kQ6SER.D",
   "c43-r1-north[north17[base,ln[o,o:kQ6SER.M",
   "c43-r1-north[north17[base,ln[o,o:kQ6SER.A",
   "c43-r1-north[north17[base,ln[o,o:kQ6SER.P",
   "c43-r1-north[north17[base,ln[o,o:kQ6SER.E",
   "c43-r1-north[north17[base,ln[o,o:kQ6SER.HEAD,1",
   "z9-down[z9-down[c43-r1-north[north17[base,lo[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,ln[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,bi[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,cp[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,branch[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,q[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,d[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,sa[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,store[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,np[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,even-jog[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,even-drop[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,odd-repair[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,return[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[bridge,o,o:kQ6SER.",
   "c43-r1-guide-in[o,Q6SER.",
   "c43-r1-edge[guide,o,Q6SER.",
   "c43-r1-guide-fork[o,Q6SER.",
   "c43-r1-reset-start[o,Q6SER-complete]",
   "c43-r1-reset-start[o,dormant-Q6SER.",
   "c43-r1-Q6SER-double-in[o,Q6SER.",
   "c43-r1-Q6SER-double-out[o,Q6SER.",
   "c43-r1-edge[Q6SER,double-store,o,Q6SER.",
   "c43-r1-Q6SEAL-mark[c43-r1-guide-in[o,Q6SER.",
   "c43-r1-edge[Q6SEAL,mark,c43-r1-guide-in[o,Q6SER.",
   "c43-r1-Q6SER[backwrite,o,",
   "c43-r1-edge[Q6SER,backwrite,o,"]

end Tile.Construction.Family.OwnedSplit



end

-- source: Tile.Construction.Family.DecimalNames
section

set_option autoImplicit false

namespace Tile.Construction.Family.DecimalNames

/-- Generic base-ten inverse; this is NOT an enumeration of station states. -/
def decodeDecimal (cs : List Char) : Nat :=
  Nat.ofDigitChars 10 cs 0

end Tile.Construction.Family.DecimalNames



end

-- source: Tile.Construction.Family.OwnedSpellInjNoAt
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSpellInjNoAt

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Family.OwnedSpellInjFree

/-- The list has no `@`. -/
def NoAt (a : List Char) : Prop := '@' ∉ a

end Tile.Construction.Family.OwnedSpellInjNoAt



end

-- source: Tile.Construction.Family.OwnedFamRet
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamRet

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedFamHeads

/-- Stems of the stripped (driver-free) RET labels. -/
def strippedStems : List String :=
  ["c43-r1-win-climb[in]", "c43-r1-ret[", "c43-r1-seed-link", "c43-r1-R5-centre-port["]

/-- Stems of all RET labels: the two raw driver stems, then the stripped ones. -/
def retStems : List String :=
  "c43-r1-PRB:win-climb[in]" :: "c43-r1-RET:" :: strippedStems

end Tile.Construction.Family.OwnedFamRet



end

-- source: Tile.Construction.Family.FirstLNReceiver
section

set_option autoImplicit false

namespace Tile.Construction.Family.FirstLnFOwner

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm)

open Tile.Construction.Family.F0TaggedCore (FGlue render)

abbrev Parity := Tile.Construction.Passes.Delay.Control.Parity

end Tile.Construction.Family.FirstLnFOwner

namespace Tile.Construction.Family.InitialLnZ10B

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

namespace Z10B

end Z10B

end Tile.Construction.Family.InitialLnZ10B

namespace Tile.Construction.Family.FirstLNOwner

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm)

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamRet

end Tile.Construction.Family.FirstLNOwner

namespace Tile.Construction.Family.FirstLNContact

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (initial)

open Tile.Construction.Passes.Lift.Lft1Spelling (northPortSpell)

end Tile.Construction.Family.FirstLNContact



end

-- source: Tile.Construction.Family.FRootTrv
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Family.FRoot

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

namespace FTrv

/-- Every present face label of `t` begins with a separating stem. -/
def TileStem (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → Stem l

/-- Every placed tile of `L` has only stemmed face labels. -/
def AllStem (L : List (Position 3 × PhysicalTile 3 String)) : Prop :=
  ∀ x ∈ L, TileStem x.2

section Shared

end Shared

section TRV

end TRV

section TRVStation

end TRVStation

section TRVRoute

end TRVRoute

section DLY

open Tile.Construction.Passes.Delay.Core

end DLY

end FTrv

end Tile.Construction.Family.FRoot



end

-- source: Tile.Construction.Family.FRootTdn
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Family.FRoot

namespace FTdn

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core

namespace TdnStem

/-- Every present face of the tile carries a label with a separating stem. -/
def TS (t : PhysicalTile 3 String) : Prop := ∀ e l, t e = some l → Stem l

/-- An optional face value is absent or a stemmed label. -/
def OS (v : Option String) : Prop := ∀ l, v = some l → Stem l

end TdnStem

end FTdn

end Tile.Construction.Family.FRoot



end

-- source: Tile.Construction.Family.LabelOwnershipCore
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry

namespace Family

/-- Every nonblank generator face satisfies a direction-sensitive label grammar.
The contract refers to the source generator and leaves blank faces unrestricted. -/
def FaceLabelsIn {Label : Type} (F : Family Label)
    (P : Direction 3 → Label → Prop) : Prop :=
  ∀ (i : F.Index) (e : Direction 3) (l : Label),
    F.gen i e = some l → P e l

end Family

end Tile.Construction.Family



end

-- source: Tile.Construction.Family.OwnedSpellInjChars
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSpellInjChars

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

def parityChars (p : Parity) : List Char := if p then ['o'] else ['e']

def boolChars (b : Bool) : List Char := if b then ['1'] else ['0']

/-- Decimal digits of a natural number; `toString n` is by definition their string. -/
def natChars (n : Nat) : List Char := Nat.toDigits 10 n

def bitsChars : List Bool → List Char
  | [] => []
  | false :: xs => ['0'] ++ bitsChars xs
  | true :: xs => ['1'] ++ bitsChars xs

def nameChars : State → List Char
  | .head => ['Q', '6', 'S', 'E', 'R', '.', 'H', 'E', 'A', 'D']
  | .bad => ['Q', '6', 'S', 'E', 'R', '.', 'B', 'A', 'D']
  | .done => ['Q', '6', 'S', 'E', 'R', '.', 'D', 'O', 'N', 'E', '.', '1', '5', '.', '0', '.', 'p']
  | .d0 p => ['Q', '6', 'S', 'E', 'R', '.', 'D', '0', '.', '0', '.', '0', '.', 'p'] ++ bitsChars p.1
  | .d1 p => ['Q', '6', 'S', 'E', 'R', '.', 'D', '1', '.', '0', '.', '0', '.', 'p'] ++ bitsChars p.1
  | .mark p => ['Q', '6', 'S', 'E', 'R', '.', 'M', 'A', 'R', 'K', '.', '0', '.', '0', '.', 'p'] ++ bitsChars p.1
  | .a i saved p =>
      ['Q', '6', 'S', 'E', 'R', '.', 'A', '.'] ++ natChars (i.val + 1) ++ ['.'] ++ boolChars saved ++
        ['.', 'p'] ++ bitsChars p.1
  | .b i p => ['Q', '6', 'S', 'E', 'R', '.', 'B', '.'] ++ natChars (i.val + 1) ++ ['.', '0', '.', 'p'] ++ bitsChars p.1
  | .body p => ['Q', '6', 'S', 'E', 'R', '.', 'B', 'O', 'D', 'Y', '.', '1', '5', '.', '0', '.', 'p'] ++ bitsChars p.1
  | .probe p => ['Q', '6', 'S', 'E', 'R', '.', 'P', '.', '1', '5', '.', '0', '.', 'p'] ++ bitsChars p.1
  | .ending p => ['Q', '6', 'S', 'E', 'R', '.', 'E', '.', '1', '5', '.', '0', '.', 'p'] ++ bitsChars p.1

def stateChars (p : Parity) (s : State) : List Char :=
  parityChars p ++ [':', 'k'] ++ nameChars s

def transitionChars (tr : Transition) : List Char :=
  parityChars tr.parity ++ [','] ++ stateChars tr.parity tr.current ++ [','] ++
    boolChars tr.readBit ++ [','] ++ boolChars tr.writtenBit ++ [','] ++
    stateChars tr.parity tr.next

def northBaseChars (raw : List Char) : List Char :=
  ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e', ','] ++ raw ++ [']', ']']

def storeEdgeChars : StoreEdge → List Char
  | .saSa2 => ['s', 'a', '-', 's', 'a', '2']
  | .saSb => ['s', 'a', '-', 's', 'b']
  | .sbSc => ['s', 'b', '-', 's', 'c']

/-- The direction word of a bridge port. -/
def dirChars (outgoing : Bool) : List Char := if outgoing then ['o', 'u', 't'] else ['i', 'n']

def northPortChars : NorthPort → List Char
  | .lo p s n => northBaseChars <|
      ['l', 'o', '['] ++ parityChars p ++ [','] ++ stateChars p s ++ [','] ++
        natChars n ++ [']']
  | .ln p s n => northBaseChars <|
      ['l', 'n', '['] ++ parityChars p ++ [','] ++ stateChars p s ++ [','] ++
        natChars n.val ++ [']']
  | .bi p s => northBaseChars <|
      ['b', 'i', '['] ++ parityChars p ++ [','] ++ stateChars p s ++ [']']
  | .cp p s => northBaseChars <|
      ['c', 'p', '['] ++ parityChars p ++ [','] ++ stateChars p s ++ [']']
  | .branch p s b => northBaseChars <|
      ['b', 'r', 'a', 'n', 'c', 'h', '['] ++ parityChars p ++ [','] ++ stateChars p s ++ [','] ++
        boolChars b ++ [']']
  | .q p s b => northBaseChars <|
      ['q', '['] ++ parityChars p ++ [','] ++ stateChars p s ++ [','] ++
        boolChars b ++ [']']
  | .d p s b => northBaseChars <|
      ['d', '['] ++ parityChars p ++ [','] ++ stateChars p s ++ [','] ++
        boolChars b ++ [']']
  | .sa p s b => northBaseChars <|
      ['s', 'a', '['] ++ parityChars p ++ [','] ++ stateChars p s ++ [','] ++
        boolChars b ++ [']']
  | .store tr edge => northBaseChars <|
      ['s', 't', 'o', 'r', 'e', '['] ++ transitionChars tr ++ [','] ++ storeEdgeChars edge ++ [']']
  | .northPath tr edge => northBaseChars <|
      ['n', 'p', '['] ++ transitionChars tr ++ [','] ++ natChars edge ++ [']']
  | .evenJog tr edge => northBaseChars <|
      ['e', 'v', 'e', 'n', '-', 'j', 'o', 'g', '['] ++ transitionChars tr ++ [','] ++ natChars edge.val ++ [']']
  | .evenDrop tr edge => northBaseChars <|
      ['e', 'v', 'e', 'n', '-', 'd', 'r', 'o', 'p', '['] ++ transitionChars tr ++ [','] ++ natChars edge.val ++ [']']
  | .oddRepair tr edge => northBaseChars <|
      ['o', 'd', 'd', '-', 'r', 'e', 'p', 'a', 'i', 'r', '['] ++ transitionChars tr ++ [','] ++ natChars edge ++ [']']
  | .returnPath tr edge => northBaseChars <|
      ['r', 'e', 't', 'u', 'r', 'n', '['] ++ transitionChars tr ++ [','] ++ natChars edge ++ [']']
  | .bridge tr number outgoing =>
      ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r', 'i', 'd', 'g', 'e', ','] ++ transitionChars tr ++ [','] ++
        natChars number.val ++ [','] ++ dirChars outgoing ++ [']', ']']

def guidePortChars (p : Parity) (s : State) : GuidePort → List Char
  | .entrance => ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'i', 'n', '['] ++ parityChars p ++ [','] ++
      nameChars s ++ [']']
  | .edge i => ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ','] ++ parityChars p ++ [','] ++
      nameChars s ++ [','] ++ natChars i.val ++ [']']
  | .fork => ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'f', 'o', 'r', 'k', '['] ++ parityChars p ++ [','] ++
      nameChars s ++ [']']

def resetKeyChars : ResetKey → List Char
  | .complete => ['Q', '6', 'S', 'E', 'R', '-', 'c', 'o', 'm', 'p', 'l', 'e', 't', 'e']
  | .dormant s => ['d', 'o', 'r', 'm', 'a', 'n', 't', '-'] ++ nameChars s

/-- The source spelling of a typed station label, as a character list. -/
def labelChars : Label → List Char
  | .north g => northPortChars g
  | .downDown g => ['z', '9', '-', 'd', 'o', 'w', 'n', '[', 'z', '9', '-', 'd', 'o', 'w', 'n', '['] ++ labelChars g ++ [']', ']']
  | .entryRoute => ['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'R', '[', 'e', 'n', 't', 'r', 'y', '-', 'r', 'o', 'u', 't', 'e', ']']
  | .guide p s port => guidePortChars p s port
  | .resetStart p key =>
      ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '['] ++ parityChars p ++ [','] ++
        resetKeyChars key ++ [']']
  | .doubleIn p s b =>
      ['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'R', '-', 'd', 'o', 'u', 'b', 'l', 'e', '-', 'i', 'n', '['] ++ parityChars p ++ [','] ++
        nameChars s ++ [','] ++ boolChars b ++ [']']
  | .doubleOut p s b =>
      ['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'R', '-', 'd', 'o', 'u', 'b', 'l', 'e', '-', 'o', 'u', 't', '['] ++ parityChars p ++ [','] ++
        nameChars s ++ [','] ++ boolChars b ++ [']']
  | .doubleEdge p s b i =>
      ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'Q', '6', 'S', 'E', 'R', ',', 'd', 'o', 'u', 'b', 'l', 'e', '-', 's', 't', 'o', 'r', 'e', ','] ++ parityChars p ++
        [','] ++ nameChars s ++ [','] ++ boolChars b ++ [','] ++
        natChars i.val ++ [']']
  | .markIn p s =>
      ['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'A', 'L', '-', 'm', 'a', 'r', 'k', '['] ++ guidePortChars p s GuidePort.entrance ++ [']']
  | .markEdge p s i =>
      ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'Q', '6', 'S', 'E', 'A', 'L', ',', 'm', 'a', 'r', 'k', ','] ++
        guidePortChars p s GuidePort.entrance ++ [','] ++ natChars i ++ [']']
  | .backwriteIn => ['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'R', '[', 'b', 'a', 'c', 'k', 'w', 'r', 'i', 't', 'e', ',', 'o', ',', 'i', 'n', ']']
  | .backwriteEdge i =>
      ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'Q', '6', 'S', 'E', 'R', ',', 'b', 'a', 'c', 'k', 'w', 'r', 'i', 't', 'e', ',', 'o', ','] ++ natChars i.val ++ [']']
  | .backwriteResume => ['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'R', '[', 'b', 'a', 'c', 'k', 'w', 'r', 'i', 't', 'e', ',', 'o', ',', 'r', 'e', 's', 'u', 'm', 'e', ']']

end Tile.Construction.Family.OwnedSpellInjChars



end

-- source: Tile.Construction.Family.OwnedSpellInjFields
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSpellInjFields

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Family.OwnedSpellInjChars

open Tile.Construction.Family.OwnedSpellInjFree

/-- The character at a fixed position (`'x'` past the end). -/
def nth : List Char → Nat → Char
  | [], _ => 'x'
  | c :: _, 0 => c
  | _ :: l, n + 1 => nth l n

/-- Constructor key of a state name, read at positions 6 and 7 (after `Q6SER.`). -/
def nameKey (l : List Char) : Nat :=
  if nth l 6 = 'H' then 0
  else if nth l 6 = 'B' then (if nth l 7 = 'A' then 1 else if nth l 7 = '.' then 7 else 8)
  else if nth l 6 = 'D' then (if nth l 7 = 'O' then 2 else if nth l 7 = '0' then 3 else 4)
  else if nth l 6 = 'M' then 5
  else if nth l 6 = 'A' then 6
  else if nth l 6 = 'P' then 9
  else 10

def nameIdx : State → Nat
  | .head => 0
  | .bad => 1
  | .done => 2
  | .d0 _ => 3
  | .d1 _ => 4
  | .mark _ => 5
  | .a _ _ _ => 6
  | .b _ _ => 7
  | .body _ => 8
  | .probe _ => 9
  | .ending _ => 10

/-- Key of a store-edge name, read at positions 1 and 4. -/
def storeKey (l : List Char) : Nat :=
  if nth l 1 = 'b' then 2 else if nth l 4 = 'a' then 0 else 1

def storeIdx : StoreEdge → Nat
  | .saSa2 => 0
  | .saSb => 1
  | .sbSc => 2

/-- Key of a reset key, read at position 0. -/
def resetKeyKey (l : List Char) : Nat := if nth l 0 = 'Q' then 0 else 1

def resetKeyIdx : ResetKey → Nat
  | .complete => 0
  | .dormant _ => 1

end Tile.Construction.Family.OwnedSpellInjFields



end

-- source: Tile.Construction.Family.OwnedFamOddHeads
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamOddHeads

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

/-- Odd north ports. -/
def NorthOdd : NorthPort → Prop
  | .lo p _ _ => p = true
  | .ln p _ _ => p = true
  | .bi p _ => p = true
  | .cp p _ => p = true
  | .branch p _ _ => p = true
  | .q p _ _ => p = true
  | .d p _ _ => p = true
  | .sa p _ _ => p = true
  | .store tr _ => tr.parity = true
  | .northPath tr _ => tr.parity = true
  | .evenJog tr _ => tr.parity = true
  | .evenDrop tr _ => tr.parity = true
  | .oddRepair tr _ => tr.parity = true
  | .returnPath tr _ => tr.parity = true
  | .bridge tr _ _ => tr.parity = true

end Tile.Construction.Family.OwnedFamOddHeads



end

-- source: Tile.Construction.Family.FRootTdm
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Family.FRoot

namespace FTdm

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

end FTdm

end Tile.Construction.Family.FRoot



end

-- source: Tile.Construction.Family.EdgeFree
section

set_option autoImplicit false

namespace Tile.Construction.Family.FamNativeCentre

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

/-- The RACE55 bridge-edge stem (`Race55Source.baseSpell (.apexEdge p k)` up to its
parity field): every bridge edge label of every side and frame begins with it. -/
def edgeStem : String := "c43-r1-edge[R5-apex39,"

namespace Z10BEdgeProof

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

/-- A witnessed character, before the end of the fixed edge stem, differs. -/
def Head (ℓ : String) : Prop :=
  ∃ k c, k < edgeStem.toList.length ∧ ℓ.toList[k]? = some c ∧
    some c ≠ edgeStem.toList[k]?

/-- Face labels of a family all have a character separating them from the centre stem. -/
abbrev FaceHead (F : Family String) : Prop := F.FaceLabelsIn (fun _ ℓ => Head ℓ)

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

end Z10BEdgeProof

end Tile.Construction.Family.FamNativeCentre



end

-- source: Tile.Construction.Family.FNsFrameZero
section

set_option autoImplicit false

namespace Tile.Construction.Family.FNsFrameZero

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

/-- The common head of the FUP and FAN namespaces, spelled out. -/
abbrev gList : List Char := ['c', '4', '3', '-', 'r', '1', '-', 'F']

/-- One separating character from `c43-r1-F` among the first eight. -/
def Head (ℓ : String) : Prop :=
  ∃ k, k < 8 ∧ ∃ c, ℓ.toList[k]? = some c ∧ some c ≠ gList[k]?

abbrev FaceHead (F : Family String) : Prop := F.FaceLabelsIn (fun _ ℓ => Head ℓ)

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

end Tile.Construction.Family.FNsFrameZero



end

-- source: Tile.Construction.Family.OwnedFrameTurn
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFrame

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Frames.Frozen

/-- The turn of frame `j` (the lane frame's `σ` of the side `s` with `opp s = j`, pointwise
`QuarterTurn.rotateDirection (rhoPow j)`). -/
abbrev turnJ (j : Fin 4) : Equiv.Perm (Direction 3) :=
  FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)

end Tile.Construction.Family.OwnedFrame



end

-- source: Tile.Construction.Family.FLaunchFree
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Family.FLaunchFree

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

namespace FLaunchStructuralProof

/-- A head that separates from `c43-r1-BF` (prefix-incomparable) and begins none of the sixteen
framed `FUP`/`LFT` launch labels (`Z10BInert.launchChars`). -/
def CentreSep (p : String) : Prop :=
  Tile.Construction.Prefix.Q6ECodebook.incomparable Tile.Construction.FrameZero.Z10BInert.bfLit
      p.toList = true ∧
    ∀ L ∈ Tile.Construction.FrameZero.Z10BInert.launchChars, ¬ p.toList <+: L

instance (p : String) : Decidable (CentreSep p) := by
  unfold CentreSep
  infer_instance

/-- A literal centre-separating head followed by an arbitrary suffix. -/
def CentreStem (ℓ : String) : Prop :=
  ∃ p rest, CentreSep p ∧ ℓ = p ++ rest

/-- The side digit follows this common FUP launch prefix. -/
def fupLaunchPrefix : String := "c43-r1-FUP"

/-- The unframed LFT launch head depends only on parity. -/
def lftLaunchHead (par : Bool) : String :=
  if par then "c43-r1-north[north17[base,lo[e,e:kLFT1.H,3]]]"
  else "c43-r1-north[north17[base,lo[o,o:kLFT1.H,3]]]"

/-- The canonical-side source rule is independent of every frame suffix. -/
def lftLaunchRule (par : Bool) : String :=
  Tile.Construction.Family.SelectKeyedRoute.launchSpell 0 par .bterm

namespace FLCTrv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

/-- Every present face label of `t` begins with a separating stem. -/
def TileStem (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → CentreStem l

/-- Every placed tile of `L` has only stemmed face labels. -/
def AllStem (L : List (Position 3 × PhysicalTile 3 String)) : Prop :=
  ∀ x ∈ L, TileStem x.2

section TRV

end TRV

section TRVStation

end TRVStation

section TRVRoute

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
  ∀ e l, t e = some l → CentreStem l

/-- Every placed tile of `L` has stems on all its faces. -/
def MovesStem (L : List Tile.Construction.Passes.Tdm.North.Move) : Prop := ∀ m ∈ L,
    TileStem m.2

end TdmHard

end FLCTdm

namespace FLCTdn

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core

namespace TdnStem

/-- Every present face of the tile carries a label with a separating stem. -/
def TS (t : PhysicalTile 3 String) : Prop := ∀ e l, t e = some l → CentreStem l

/-- An optional face value is absent or a stemmed label. -/
def OS (v : Option String) : Prop := ∀ l, v = some l → CentreStem l

end TdnStem

end FLCTdn

open Tile.Construction.Family.F0TaggedCore

end FLaunchStructuralProof

end Tile.Construction.Family.FLaunchFree



end

-- source: Tile.Construction.Family.OwnedSpellInjNorth
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSpellInjNorth

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Family.OwnedSpellInjChars

open Tile.Construction.Family.OwnedSpellInjFree

open Tile.Construction.Family.OwnedSpellInjFields

/-- Constructor key of a north-port spelling: position 22 separates `base,` from `bridge,`;
positions 26, 27 and 31 read the port word. -/
def northKey (l : List Char) : Nat :=
  if nth l 22 = 'r' then 14
  else if nth l 26 = 'l' then (if nth l 27 = 'o' then 0 else 1)
  else if nth l 26 = 'b' then (if nth l 27 = 'i' then 2 else 4)
  else if nth l 26 = 'c' then 3
  else if nth l 26 = 'q' then 5
  else if nth l 26 = 'd' then 6
  else if nth l 26 = 's' then (if nth l 27 = 'a' then 7 else 8)
  else if nth l 26 = 'n' then 9
  else if nth l 26 = 'e' then (if nth l 31 = 'j' then 10 else 11)
  else if nth l 26 = 'o' then 12
  else 13

def northIdx : NorthPort → Nat
  | .lo _ _ _ => 0
  | .ln _ _ _ => 1
  | .bi _ _ => 2
  | .cp _ _ => 3
  | .branch _ _ _ => 4
  | .q _ _ _ => 5
  | .d _ _ _ => 6
  | .sa _ _ _ => 7
  | .store _ _ => 8
  | .northPath _ _ => 9
  | .evenJog _ _ => 10
  | .evenDrop _ _ => 11
  | .oddRepair _ _ => 12
  | .returnPath _ _ => 13
  | .bridge _ _ _ => 14

end Tile.Construction.Family.OwnedSpellInjNorth



end

-- source: Tile.Construction.Family.OwnedSpellInj
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSpellInj

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Family.OwnedSpellInjChars

open Tile.Construction.Family.OwnedSpellInjFree

open Tile.Construction.Family.OwnedSpellInjFields

open Tile.Construction.Family.OwnedSpellInjNorth

/-- Key of a guide-port spelling: `c43-r1-edge[` at position 7, `in`/`fork` at 13. -/
def guideKey (l : List Char) : Nat :=
  if nth l 7 = 'e' then 1 else if nth l 13 = 'i' then 0 else 2

def guideIdx : GuidePort → Nat
  | .entrance => 0
  | .edge _ => 1
  | .fork => 2

/-- Constructor key of a label spelling, read at fixed positions of the literal head. The
three guide-port shapes share the key 3. -/
def labelKey (l : List Char) : Nat :=
  if nth l 0 = 'z' then 1
  else if nth l 7 = 'n' then 0
  else if nth l 7 = 'g' then 3
  else if nth l 7 = 'r' then 4
  else if nth l 7 = 'Q' then
    (if nth l 11 = 'A' then 8
     else if nth l 12 = '-' then (if nth l 20 = 'i' then 5 else 6)
     else if nth l 13 = 'e' then 2
     else if nth l 25 = 'i' then 10
     else 12)
  else if nth l 12 = 'g' then 3
  else if nth l 16 = 'A' then 9
  else if nth l 18 = 'd' then 7
  else 11

def labelIdx : Label → Nat
  | .north _ => 0
  | .downDown _ => 1
  | .entryRoute => 2
  | .guide _ _ _ => 3
  | .resetStart _ _ => 4
  | .doubleIn _ _ _ => 5
  | .doubleOut _ _ _ => 6
  | .doubleEdge _ _ _ _ => 7
  | .markIn _ _ => 8
  | .markEdge _ _ _ => 9
  | .backwriteIn => 10
  | .backwriteEdge _ => 11
  | .backwriteResume => 12

end Tile.Construction.Family.OwnedSpellInj



end

-- source: Tile.Construction.Family.ProbeTailOwnForeign
section

set_option autoImplicit false

namespace Tile.Construction.Family.ProbeTailOwnForeign

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamRet

open Tile.Construction.FrameZero.ProbeTailOwnClass (HP5 HProbe HReset P5Cls)

/-- The port words of the north17 base heads. -/
inductive HP5Port where
  | lo | ln | bi | cp | branch | q | d | sa | store | np | evenJog | evenDrop | oddRepair | ret

/-- The spelled port word. -/
def HP5Port.portWord : HP5Port → String
  | .lo => "lo"
  | .ln => "ln"
  | .bi => "bi"
  | .cp => "cp"
  | .branch => "branch"
  | .q => "q"
  | .d => "d"
  | .sa => "sa"
  | .store => "store"
  | .np => "np"
  | .evenJog => "even-jog"
  | .evenDrop => "even-drop"
  | .oddRepair => "odd-repair"
  | .ret => "return"

/-- The roles of the PROBE heads of one parity. -/
inductive HP5ProbeRole where
  | north (w : HP5Port)
  | bridge
  | guideIn
  | guideEdge
  | guideFork
  | resetContinue
  | resetTerminal
  | resetDormant

/-- The parity letter of a PROBE head: `o` for odd, `e` for even. -/
def hp5ParityLetter : Bool → String
  | true => "o"
  | false => "e"

/-- The head of a PROBE role at a parity. -/
def hp5ProbeSpell (p : Bool) : HP5ProbeRole → String
  | .north w => "c43-r1-north[north17[base," ++ w.portWord ++ "[" ++ hp5ParityLetter p ++ "," ++
      hp5ParityLetter p ++ ":kPROBE6."
  | .bridge => "c43-r1-north[north17[bridge," ++ hp5ParityLetter p ++ "," ++ hp5ParityLetter p ++
      ":kPROBE6."
  | .guideIn => "c43-r1-guide-in[" ++ hp5ParityLetter p ++ ",PROBE6."
  | .guideEdge => "c43-r1-edge[guide," ++ hp5ParityLetter p ++ ",PROBE6."
  | .guideFork => "c43-r1-guide-fork[" ++ hp5ParityLetter p ++ ",PROBE6."
  | .resetContinue => "c43-r1-reset-start[" ++ hp5ParityLetter p ++ ",continue]"
  | .resetTerminal => "c43-r1-reset-start[" ++ hp5ParityLetter p ++ ",terminal]"
  | .resetDormant => "c43-r1-reset-start[" ++ hp5ParityLetter p ++ ",dormant-PROBE6."

/-- The PROBE roles of one parity, in the order of `HProbe`. -/
def hp5ProbeRoles : List HP5ProbeRole :=
  [.north .lo, .north .ln, .north .bi, .north .cp, .north .branch, .north .q, .north .d,
   .north .sa, .north .store, .north .np, .north .evenJog, .north .evenDrop, .north .oddRepair,
   .north .ret, .bridge, .guideIn, .guideEdge, .guideFork, .resetContinue, .resetTerminal,
   .resetDormant]

/-- The PROBE heads spelled from their roles, odd parity first. -/
def hp5ProbeRule : List String :=
  hp5ProbeRoles.map (hp5ProbeSpell true) ++ hp5ProbeRoles.map (hp5ProbeSpell false)

/-- The class heads spelled from their roles, followed by the reset heads. -/
def hp5Rule : List String := hp5ProbeRule ++ HReset

/-- The Q6SER odd launch head (`Tile.Construction.Labels.DRPString.portLabel` begins with it). -/
def loQ6 : String := "c43-r1-north[north17[base,lo[o,o:kQ6SER."

def drpStems : List String := ["c43-r1-DRP:", loQ6]

def q6dStems : List String :=
  ["c43-r1-north[north17[base,ln[o,o:kQ6SER.", "c43-r1-north[north17[base,ln[e,e:kQ6SER.",
   "c43-r1-north[north17[base,lo[o,o:kQ6SER.", "c43-r1-north[north17[base,lo[e,e:kQ6SER."]

end Tile.Construction.Family.ProbeTailOwnForeign



end

-- source: Tile.Construction.Family.SeedTdn12Runtime
section

set_option autoImplicit false

namespace Tile.Construction.Family.SeedTdn12Runtime

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

/-- Keep the dependent station index opaque while deriving its finite role type. -/
@[irreducible] def stationCount (b : Bool) : Nat :=
  (Tile.Construction.Passes.Tdn.Station.outerBaseMoves 11 false b).length

/-- TDN.12/even source roles, retaining constructor data instead of a table. -/
inductive SourceRole where
  | station (b : Bool)
      (i : Fin (stationCount b))
  | stationBridge (b : Bool) (c : Tile.Construction.Passes.Tdn.Station.Crossing) (i : Fin 7)
  | guide (i : Fin 63)
  | fork
  | route (r : Tile.Construction.Passes.Tdn.Route.ShearedRole)
  deriving Fintype

/-- Interpret a source role by its original constructor. -/
@[simp] def sourceTile : SourceRole → PhysicalTile 3 String
  | .station b i => (Tile.Construction.Passes.Tdn.Station.outerBaseMoves 11 false b)[i.val]'(by
      simpa only [stationCount] using i.isLt) |>.2
  | .stationBridge b c i => Tile.Construction.Passes.Tdn.Station.bridgeTile 11 false b c i
  | .guide i => GlueLift.liftTile (Tile.Construction.Passes.Tdn.GuideFork.guideRelabel (11, false))
      (Tile.Construction.Passes.Tdm.GuideFamily.baseTile i)
  | .fork => Tile.Construction.Passes.Tdn.GuideFork.forkTile 11 false
  | .route r => Tile.Construction.Passes.Tdn.Route.shearedRoleTile 11 false r

end Tile.Construction.Family.SeedTdn12Runtime



end

-- source: Tile.Construction.Family.ApexSeamF0GuideFree
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

set_option linter.unusedTactic false

set_option linter.unnecessarySeqFocus false

namespace Tile.Construction.Family.ApexSeamF0GuideFree

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

/-- The RACE55 terminal-fork guide label carried by `oldFork j p` (frame `j`). -/
abbrev guideLabel (p : Bool) : String := Tile.Construction.Race.Race55Source.baseSpell
    (.guideFork p)

/-- The 21-character heads `c43-r1-guide-fork[e,P` and `c43-r1-guide-fork[o,P`. -/
def guideHead (p : Bool) : String :=
  if p then "c43-r1-guide-fork[o,P" else "c43-r1-guide-fork[e,P"

/-- `l` is prefix-incomparable with both guide heads. -/
def GSep (l : String) : Prop :=
  (¬ l.toList <+: (guideHead false).toList ∧ ¬ (guideHead false).toList <+: l.toList) ∧
  (¬ l.toList <+: (guideHead true).toList ∧ ¬ (guideHead true).toList <+: l.toList)

instance (l : String) : Decidable (GSep l) := by unfold GSep; infer_instance

/-- A guide-separating literal head followed by an arbitrary suffix. -/
def GStem (l : String) : Prop := ∃ h rest, GSep h ∧ l = h ++ rest

/-- Decode a byte list in which every byte is ASCII; fail on any byte `≥ 128`. -/
def asciiDecode : List UInt8 → Option (List Char)
  | [] => some []
  | b :: bs => if b.toNat < 128 then (asciiDecode bs).map (Char.ofNat b.toNat :: ·) else none

/-- Neither list is a prefix of the other. -/
def incomparable (q cs : List Char) : Bool := !(q.isPrefixOf cs) && !(cs.isPrefixOf q)

/-- The byte-level separation check run by the kernel at every literal leaf. -/
def gsepB (l : String) : Bool :=
  match asciiDecode l.toByteArray.data.toList with
  | some cs =>
    incomparable ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'f', 'o', 'r',
      'k', '[', 'e', ',', 'P'] cs &&
    incomparable ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'f', 'o', 'r',
      'k', '[', 'o', ',', 'P'] cs
  | none => false

/-- No frame image of `l` is a frame image of a RACE55 terminal-fork guide label. -/
def GuideFree (l : String) : Prop :=
  ∀ (s j : Fin 4) (p : Bool), Tile.Construction.Frames.Frozen.label s l ≠
      Tile.Construction.Frames.Frozen.label j (guideLabel p)

/-- The catalog frame image of a frame-zero source tile
(`Tile.Construction.Native.KeyParams.frameTile`). -/
abbrev frameTile (s : Fin 4) (t : PhysicalTile 3 String) : PhysicalTile 3 String :=
  GlueLift.liftTile Tile.Construction.Family.F0TaggedCore.render
    ((FrameAction.standard String).rotateTile s
      (GlueLift.liftTile (FrameAction.tag0 String) t))

namespace FLCTrv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

/-- Every present face label of `t` begins with a separating stem. -/
def TileStem (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → GStem l

/-- Every placed tile of `L` has only stemmed face labels. -/
def AllStem (L : List (Position 3 × PhysicalTile 3 String)) : Prop :=
  ∀ x ∈ L, TileStem x.2

section TRV

end TRV

section TRVStation

end TRVStation

section TRVRoute

end TRVRoute

end FLCTrv

namespace FLCLft

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Reader

open Tile.Construction.Passes.Lift.Lft1Store

open Tile.Construction.Passes.Lift.Lft1Return

open Tile.Construction.Passes.Lift.Lft1Guide

open Tile.Construction.Passes.Lift.Lft1Station

open Tile.Construction.Passes.Lift.Lft1Route

open Tile.Construction.Passes.Lift.Lft1Shear

/-- Every present face of `t` carries a label satisfying `P`. -/
def TileIn (P : String → Prop) (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → P l

/-- Every placed tile of `xs` satisfies `TileIn P`. -/
def AllIn (P : String → Prop) (xs : List Move) : Prop := ∀ x ∈ xs, TileIn P x.2

section Generic

variable {P : String → Prop}

variable (hsh : ∀ g k, P (shearLabel g k))

include hsh

end Generic

end FLCLft

namespace FLCTdn

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core

namespace TdnStem

/-- Every present face of the tile carries a label with a separating stem. -/
def TS (t : PhysicalTile 3 String) : Prop := ∀ e l, t e = some l → GStem l

/-- An optional face value is absent or a stemmed label. -/
def OS (v : Option String) : Prop := ∀ l, v = some l → GStem l

end TdnStem

end FLCTdn

end Tile.Construction.Family.ApexSeamF0GuideFree



end


