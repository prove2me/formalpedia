-- Prove2me | Definitions.hex_e8.hex_74.Def_Tile_Construction_Family_FProbeHeadsL
-- name    : Tile_Construction_Family_FProbeHeadsL
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:12:32.057231+00:00
-- url     : https://prove2.me/theorems/e87451a7-97ec-413b-bd0f-e5c2f44c4b83
-- title:
--   Tile.Construction.Family.FProbeHeadsL
-- statement:
--   The combined PROBE/reset/CHAIN heads as character lists.
--
--   Definition layer of module `Tile.Construction.Family.FProbeHeadsL` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/FProbeHeadsL.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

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

set_option autoImplicit false

namespace Tile.Construction.Family.FProbe

/-- The combined heads as character lists. -/
def HL : List (List Char) :=
  [['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s',
      'e',',','l','o','[','o',',','o',':','k','P','R','O','B','E','6','.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s',
       'e',',','l','n','[','o',',','o',':','k','P','R','O','B','E','6','.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s',
       'e',',','b','i','[','o',',','o',':','k','P','R','O','B','E','6','.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s',
       'e',',','c','p','[','o',',','o',':','k','P','R','O','B','E','6','.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s',
       'e',',','b','r','a','n','c','h','[','o',',','o',':','k','P','R','O','B','E','6','.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s',
       'e',',','q','[','o',',','o',':','k','P','R','O','B','E','6','.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s',
       'e',',','d','[','o',',','o',':','k','P','R','O','B','E','6','.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s',
       'e',',','s','a','[','o',',','o',':','k','P','R','O','B','E','6','.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s',
       'e',',','s','t','o','r','e','[','o',',','o',':','k','P','R','O','B','E','6','.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s',
       'e',',','n','p','[','o',',','o',':','k','P','R','O','B','E','6','.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s',
       'e',',','e','v','e','n','-','j','o','g','[','o',',','o',':','k','P','R','O','B','E','6','.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s',
       'e',',','e','v','e','n','-','d','r','o','p','[','o',',','o',':','k','P','R','O','B','E','6',
       '.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s',
       'e',',','o','d','d','-','r','e','p','a','i','r','[','o',',','o',':','k','P','R','O','B','E',
       '6','.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s',
       'e',',','r','e','t','u','r','n','[','o',',','o',':','k','P','R','O','B','E','6','.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','r','i',
       'd','g','e',',','o',',','o',':','k','P','R','O','B','E','6','.'],
   ['c','4','3','-','r','1','-','g','u','i','d','e','-','i','n','[','o',',','P','R','O','B','E','6',
       '.'],
   ['c','4','3','-','r','1','-','e','d','g','e','[','g','u','i','d','e',',','o',',','P','R','O','B',
       'E','6','.'],
   ['c','4','3','-','r','1','-','g','u','i','d','e','-','f','o','r','k','[','o',',','P','R','O','B',
       'E','6','.'],
   ['c','4','3','-','r','1','-','r','e','s','e','t','-','s','t','a','r','t','[','o',',','c','o','n',
       't','i','n','u','e',']'],
   ['c','4','3','-','r','1','-','r','e','s','e','t','-','s','t','a','r','t','[','o',',','t','e','r',
       'm','i','n','a','l',']'],
   ['c','4','3','-','r','1','-','r','e','s','e','t','-','s','t','a','r','t','[','o',',','d','o','r',
       'm','a','n','t','-','P','R','O','B','E','6','.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s',
       'e',',','l','o','[','e',',','e',':','k','P','R','O','B','E','6','.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s',
       'e',',','l','n','[','e',',','e',':','k','P','R','O','B','E','6','.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s',
       'e',',','b','i','[','e',',','e',':','k','P','R','O','B','E','6','.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s',
       'e',',','c','p','[','e',',','e',':','k','P','R','O','B','E','6','.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s',
       'e',',','b','r','a','n','c','h','[','e',',','e',':','k','P','R','O','B','E','6','.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s',
       'e',',','q','[','e',',','e',':','k','P','R','O','B','E','6','.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s',
       'e',',','d','[','e',',','e',':','k','P','R','O','B','E','6','.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s',
       'e',',','s','a','[','e',',','e',':','k','P','R','O','B','E','6','.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s',
       'e',',','s','t','o','r','e','[','e',',','e',':','k','P','R','O','B','E','6','.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s',
       'e',',','n','p','[','e',',','e',':','k','P','R','O','B','E','6','.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s',
       'e',',','e','v','e','n','-','j','o','g','[','e',',','e',':','k','P','R','O','B','E','6','.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s',
       'e',',','e','v','e','n','-','d','r','o','p','[','e',',','e',':','k','P','R','O','B','E','6',
       '.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s',
       'e',',','o','d','d','-','r','e','p','a','i','r','[','e',',','e',':','k','P','R','O','B','E',
       '6','.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s',
       'e',',','r','e','t','u','r','n','[','e',',','e',':','k','P','R','O','B','E','6','.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','r','i',
       'd','g','e',',','e',',','e',':','k','P','R','O','B','E','6','.'],
   ['c','4','3','-','r','1','-','g','u','i','d','e','-','i','n','[','e',',','P','R','O','B','E','6',
       '.'],
   ['c','4','3','-','r','1','-','e','d','g','e','[','g','u','i','d','e',',','e',',','P','R','O','B',
       'E','6','.'],
   ['c','4','3','-','r','1','-','g','u','i','d','e','-','f','o','r','k','[','e',',','P','R','O','B',
       'E','6','.'],
   ['c','4','3','-','r','1','-','r','e','s','e','t','-','s','t','a','r','t','[','e',',','c','o','n',
       't','i','n','u','e',']'],
   ['c','4','3','-','r','1','-','r','e','s','e','t','-','s','t','a','r','t','[','e',',','t','e','r',
       'm','i','n','a','l',']'],
   ['c','4','3','-','r','1','-','r','e','s','e','t','-','s','t','a','r','t','[','e',',','d','o','r',
       'm','a','n','t','-','P','R','O','B','E','6','.'],
   ['c','4','3','-','r','1','-','e','d','g','e','[','t','a','i','l',','],
   ['c','4','3','-','r','1','-','e','d','g','e','[','l','o','w','e','r',','],
   ['c','4','3','-','r','1','-','e','d','g','e','[','w','e','s','t',','],
   ['c','4','3','-','r','1','-','e','d','g','e','[','h','e','a','d',','],
   ['c','4','3','-','r','1','-','e','d','g','e','[','b','r','i','d','g','e',','],
   ['c','4','3','-','r','1','-','r','e','s','e','t','-','t','a','i','l','-','f','o','r','k','['],
   ['c','4','3','-','r','1','-','r','e','s','e','t','-','l','o','w','e','r','['],
   ['c','4','3','-','r','1','-','r','e','s','e','t','-','w','e','s','t','-','i','n','['],
   ['c','4','3','-','r','1','-','r','e','s','e','t','-','a','r','r','i','v','e','['],
   ['c','4','3','-','r','1','-','r','e','s','e','t','-','u','p','p','e','r','['],
   ['c','4','3','-','r','1','-','r','2','-','p','o','r','t','[',']'],
   ['c','4','3','-','r','1','-','Q','6','S','E','R','-','w','o','r','k','i','n','g','-','r','e','s',
       'e','t','['],
   ['c','4','3','-','r','1','-','Q','6','S','E','R','-','p','e','r','i','o','d','i','c','-','r','e',
       't','u','r','n','['],
   ['c','4','3','-','r','1','-','Q','6','S','E','R','-','d','i','r','e','c','t','-','r','e','t','u',
       'r','n','['],
   ['c','4','3','-','r','1','-','Q','6','S','E','A','L','-','o','d','d','[']]

/-- Prefix-incomparability with every head, on character lists. -/
def SepL (a : List Char) (L : List (List Char)) : Prop :=
  ∀ h ∈ L, ¬ a <+: h ∧ ¬ h <+: a

instance (a : List Char) (L : List (List Char)) : Decidable (SepL a L) := by
  unfold SepL; infer_instance

end Tile.Construction.Family.FProbe


