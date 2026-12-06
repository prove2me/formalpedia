-- Prove2me | Definitions.hex_14.hex_32.Def_Tile_Construction_Odd_SlotReceiver
-- name    : Tile_Construction_Odd_SlotReceiver
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:53:04.786981+00:00
-- url     : https://prove2.me/theorems/1432c4dd-9c67-4e98-ae1b-30112c440396
-- title:
--   Tile.Construction.Odd.SlotReceiver
-- statement:
--   The original odd all-slot receiving fibre.  Source rows, original.
--
--   Definition layer of module `Tile.Construction.Odd.SlotReceiver` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Odd/SlotReceiver.lean

import Definitions.hex_2d.hex_02.Def_Tile_Construction_Select_Codes_grp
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
import Mathlib.Data.Nat.Nth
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

namespace Tile.Construction.Odd.SlotReceiver

open Tile.ATAM Tile.Geometry Tile.Checker

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.StoreSpelling

open Tile.Construction.Select.Select

/-- The three genuine pairs of coincident original odd template classes. -/
def AliasClass (c : Nat) : Prop :=
  c = 236 ∨ c = 247 ∨ c = 250 ∨ c = 293 ∨ c = 304 ∨ c = 307

def aliasWrite (c : Nat) : Bool := decide (293 ≤ c)

namespace Grammar

open Tile.Checker.CBPDescriptor

/-- Constructor grammar of the original odd dictionary.  Parameters are
literal source fields, never machine states or generated row values. -/
inductive Form where
  | tail (key : Fin 4)
  | edge (n : Nat)
  | guide (fork : Bool)
  | reset
  | ln (n : Fin 2)
  | lo (zero : Bool)
  | bi | cp
  | branch (bit : Bool)
  | q (bit : Bool)
  | d (bit : Bool)
  | sa (bit : Bool)
  | np (read write : Bool) (n : Nat)
  | repair (read write : Bool) (n : Nat)
  | ret (read write : Bool) (n : Nat)
  | bridge (read write : Bool) (n : Nat) (outward : Bool)
  | store (role : StoreRole true)

def bitText (b : Bool) : String := if b then "1" else "0"

def entry (arity : Nat) (key : Bool) (head : Head) (body : String) : Nat × Bool × String :=
  (arity,key,"c43-r1-BF0" ++ head.text ++ body)

def pairBody (stem : String) (b bp : Bool) (n : Nat) : String :=
  stem ++ "[o,o:k{0}," ++ bitText b ++ "," ++ bitText bp ++
    ",o:k{1}," ++ toString n ++ "]]]"

def Form.render : Form → Nat × Bool × String
  | .tail key => entry 0 false .edge
      ("dge[tail,o,0]#" ++ if key.val = 0 then "ALIGN" else
        if key.val = 1 then "FUP" else if key.val = 2 then "PACE" else "bterm")
  | .edge n => entry 1 false .edge ("dge[guide,o,{0}," ++ toString n ++ "]")
  | .guide fork => entry 1 false .guide (if fork then "uide-fork[o,{0}]" else "uide-in[o,{0}]")
  | .reset => entry 1 true .reset "eset-start[o,{0}]"
  | .ln n => entry 1 false .northl ("n[o,o:k{0}," ++ toString n.val ++ "]]]")
  | .lo zero => entry 1 false .northl ("o[o,o:k{0}," ++ (if zero then "0" else "3") ++ "]]]")
  | .bi => entry 1 false .northb "i[o,o:k{0}]]]"
  | .cp => entry 1 false .northc "p[o,o:k{0}]]]"
  | .branch b => entry 1 false .northb ("ranch[o,o:k{0}," ++ bitText b ++ "]]]")
  | .q b => entry 1 false .northq ("[o,o:k{0}," ++ bitText b ++ "]]]")
  | .d b => entry 1 false .northd ("[o,o:k{0}," ++ bitText b ++ "]]]")
  | .sa b => entry 1 false .northsa ("[o,o:k{0}," ++ bitText b ++ "]]]")
  | .np b bp n => entry 2 false .northn (pairBody "p" b bp n)
  | .repair b bp n => entry 2 false .northo (pairBody "dd-repair" b bp n)
  | .ret b bp n => entry 2 false .northr (pairBody "eturn" b bp n)
  | .bridge b bp n outward => entry 2 false .bridge
      ("idge,o,o:k{0}," ++ bitText b ++ "," ++ bitText bp ++ ",o:k{1}," ++
        toString n ++ "," ++ (if outward then "out" else "in") ++ "]]")
  | .store role => (2,false,role.text)

/-- Intrinsic positions of the source's monotone runs and seven joining
nodes. The predicate is not a replacement dictionary or lookup table. -/
def Form.Pos (i : Nat) : Form → Prop
  | .tail key => i = key.val
  | .edge n => n ≤ 61 ∧ i =
      if n < 2 then n+103 else if n < 12 then n+104 else if n <
                                                          22 then
                                                          n+105 else if n < 32 then n+106 else
      if n < 42 then n-24 else if n < 52 then n-23 else n-22
  | .guide fork => i = if fork then 41 else 102
  | .reset => i = 42
  | .ln n => i = 4+2*n.val
  | .lo zero => i = if zero then 101 else 5
  | .bi => i = 49
  | .cp => i = 60
  | .branch b => i = if b then 72 else 71
  | .q b => if b then i = 236 ∨ i = 293 else i = 83
  | .d b => if b then i = 247 ∨ i = 304 else i = 94
  | .sa b => if b then i = 250 ∨ i = 307 else i = 105
  | .np b bp n =>
      match b,bp with
      | false,false => n ≤ 17 ∧ i = if n < 3 then 18+11*n else if n < 9 then 40+n else 41+n
      | false,true => n ≤ 15 ∧ i = 139+n
      | true,false => n ≤ 13 ∧ i = 197+n
      | true,true => n ≤ 11 ∧ i = 254+n
  | .repair b bp n => n ≤ 4 ∧ i =
      match b,bp with
      | false,false => 62+n
      | false,true => 157+n
      | true,false => 213+n
      | true,true => 268+n
  | .ret b bp n =>
      match b,bp with
      | false,false => n ≤ 28 ∧ n ≠ 8 ∧ i =
          if n < 4 then 67+n else if n < 9 then 69+n else if n < 13 then 70+n else
          if n < 23 then 71+n else 72+n
      | false,true => n ≤ 30 ∧ n ≠ 12 ∧ i = if n < 12 then 162+n else 163+n
      | true,false => n ≤ 28 ∧ n ≠ 8 ∧ i =
          if n < 8 then 218+n else if n < 17 then 219+n else if n < 27 then 220+n else 221+n
      | true,true => n ≤ 30 ∧ n ≠ 12 ∧ i =
          if n < 12 then 273+n else if n < 19 then 274+n else if n < 29 then 275+n else 276+n
  | .bridge b bp n outward => n < 2 ∧ i =
      match b,bp with
      | false,false => if n = 0 then (if outward then 61 else 59) else (if outward then 78 else 77)
      | false,true => if n = 0 then (if outward then 156 else 155) else
                                      (if outward then 175 else 174)
      | true,false => if n = 0 then (if outward then 212 else 211) else
                                      (if outward then 227 else 226)
      | true,true => if n = 0 then (if outward then 267 else 266) else
                                      (if outward then 286 else 285)
  | .store role => i = role.classIndex

/-- A local fact about the actual descriptor at its absolute source index. -/
def Good {i : Nat} (d : Template true i) : Prop :=
  ∃ form : Form, form.Pos i ∧ Template.render i d = form.render

def AllGood : {lo n : Nat} → LocatedTree (Template true) lo n → Prop
  | _,_,.leaf _ => True
  | _,_,.node left value right => AllGood left ∧ Good value ∧ AllGood right

end Grammar

namespace Grammar

open Tile.Construction.Select.SpellInj

def oneEntry (key : Bool) (P Q : String) : TEntry := ⟨1,key,P.toList,[],Q.toList⟩

def twoEntry (P M Q : String) : TEntry := ⟨2,false,P.toList,M.toList,Q.toList⟩

def pairMid (b bp : Bool) : String :=
  "," ++ bitText b ++ "," ++ bitText bp ++ ",o:k"

def endIndex (n : Nat) : String := "," ++ toString n ++ "]]]"

def tailName (key : Fin 4) : String :=
  if key.val = 0 then "ALIGN" else if key.val = 1 then "FUP" else
  if key.val = 2 then "PACE" else "bterm"

/-- The existing scanner record, supplied by semantic source constructors.
It is not an auxiliary dictionary or a table indexed by class ordinals. -/
def Form.asEntry : Form → TEntry
  | .tail key => ⟨0,false,(":edge[tail,o,0]#" ++ tailName key).toList,[],[]⟩
  | .edge n => oneEntry false ":edge[guide,o," ("," ++ toString n ++ "]")
  | .guide fork => oneEntry false (if fork then ":guide-fork[o," else ":guide-in[o,") "]"
  | .reset => oneEntry true ":reset-start[o," "]"
  | .ln n => oneEntry false ":north[north17[base,ln[o,o:k" (endIndex n.val)
  | .lo zero => oneEntry false ":north[north17[base,lo[o,o:k" (if zero then ",0]]]" else ",3]]]")
  | .bi => oneEntry false ":north[north17[base,bi[o,o:k" "]]]"
  | .cp => oneEntry false ":north[north17[base,cp[o,o:k" "]]]"
  | .branch b => oneEntry false ":north[north17[base,branch[o,o:k" ("," ++ bitText b ++ "]]]")
  | .q b => oneEntry false ":north[north17[base,q[o,o:k" ("," ++ bitText b ++ "]]]")
  | .d b => oneEntry false ":north[north17[base,d[o,o:k" ("," ++ bitText b ++ "]]]")
  | .sa b => oneEntry false ":north[north17[base,sa[o,o:k" ("," ++ bitText b ++ "]]]")
  | .np b bp n => twoEntry ":north[north17[base,np[o,o:k" (pairMid b bp) (endIndex n)
  | .repair b bp n => twoEntry ":north[north17[base,odd-repair[o,o:k" (pairMid b bp) (endIndex n)
  | .ret b bp n => twoEntry ":north[north17[base,return[o,o:k" (pairMid b bp) (endIndex n)
  | .bridge b bp n outward => twoEntry ":north[north17[bridge,o,o:k" (pairMid b bp)
      ("," ++ toString n ++ "," ++ (if outward then "out" else "in") ++ "]]")
  | .store role =>
      let f := role.fields
      twoEntry (":north[north17[base,store[" ++ f.1 ++ "," ++ f.1 ++ ":k")
        ("," ++ bitText f.2.1 ++ "," ++ bitText f.2.2.1 ++ "," ++ f.1 ++ ":k")
        ("," ++ f.2.2.2 ++ "]]]")

open Tile.Construction.Select.StoreSpelling

/-- Read only the fixed source head, before any filled name.  These
patterns are the original displayed grammar, not an inventory lookup. -/
def northTag : List Char → Nat
  | 'l' :: 'n' :: _ => 4
  | 'l' :: 'o' :: _ => 5
  | 'b' :: 'i' :: _ => 6
  | 'c' :: 'p' :: _ => 7
  | 'b' :: 'r' :: _ => 8
  | 'q' :: _ => 9
  | 'd' :: _ => 10
  | 's' :: 'a' :: _ => 11
  | 'n' :: 'p' :: _ => 12
  | 'o' :: 'd' :: _ => 13
  | 'r' :: 'e' :: _ => 14
  | 's' :: 't' :: _ => 16
  | _ => 17

def headTag : List Char → Nat
  | ':' :: 'e' :: 'd' :: 'g' :: 'e' :: '[' :: 't' :: _ => 0
  | ':' :: 'e' :: 'd' :: 'g' :: 'e' :: '[' :: 'g' :: _ => 1
  | ':' :: 'g' :: _ => 2
  | ':' :: 'r' :: _ => 3
  | ':' :: 'n' :: 'o' :: 'r' :: 't' :: 'h' :: '[' ::
      'n' :: 'o' :: 'r' :: 't' :: 'h' :: '1' :: '7' :: '[' ::
      'b' :: 'a' :: 's' :: 'e' :: ',' :: rest => northTag rest
  | ':' :: 'n' :: 'o' :: 'r' :: 't' :: 'h' :: '[' ::
      'n' :: 'o' :: 'r' :: 't' :: 'h' :: '1' :: '7' :: '[' :: 'b' :: 'r' :: _ => 15
  | _ => 17

def Form.tag : Form → Nat
  | .tail _ => 0 | .edge _ => 1 | .guide _ => 2 | .reset => 3
  | .ln _ => 4 | .lo _ => 5 | .bi => 6 | .cp => 7 | .branch _ => 8
  | .q _ => 9 | .d _ => 10 | .sa _ => 11 | .np _ _ _ => 12
  | .repair _ _ _ => 13 | .ret _ _ _ => 14 | .bridge _ _ _ _ => 15 | .store _ => 16

end Grammar

section NativeForm

open Tile.Construction.Select.SpellInj

end NativeForm

namespace Grammar

open Tile.Checker.CBPDescriptor Tile.Construction.Select.StoreSpelling

/-- Read the first literal parity field, stopping before the first name.
The original source heads put [p, or ,p, before every placeholder. -/
def scanParity : List Char → Option Bool
  | '[' :: 'e' :: ',' :: _ => some false
  | ',' :: 'e' :: ',' :: _ => some false
  | '[' :: 'o' :: ',' :: _ => some true
  | ',' :: 'o' :: ',' :: _ => some true
  | _ :: rest => scanParity rest
  | [] => none

def ParityPrefix (parity : Bool) (text : String) : Prop :=
  ∃ P R, text = "c43-r1-BF0" ++ P ++ R ∧ NoB P ∧
    ∀ tail, scanParity (P.toList ++ tail) = some parity

def EvenNode {i : Nat} (descriptor : Template false i) : Prop :=
  ParityPrefix false (Template.render i descriptor).2.2

def EvenTree : {lo n : Nat} → LocatedTree (Template false) lo n → Prop
  | _,_,.leaf _ => True
  | _,_,.node left value right => EvenTree left ∧ EvenNode value ∧ EvenTree right

theorem even_nonStore {i : Nat} (ar : Nat) (km : Bool) (head : Head)
    (body P R : String) (hbody : body = P ++ R) (hno : NoB (head.text ++ P))
    (hpar : ∀ tail, scanParity ((head.text ++ P).toList ++ tail) = some false) :
    EvenNode (Template.nonStore (i := i) ar km head body) := by
  refine ⟨head.text ++ P,R,?_,hno,hpar⟩
  simp only [Template.render,hbody,String.append_assoc]

theorem even_store (role : StoreRole false) : EvenNode (Template.store role) := by
  let R := "{0}," ++ bitText role.fields.2.1 ++ "," ++ bitText role.fields.2.2.1 ++
    ",e:k{1}," ++ role.fields.2.2.2 ++ "]]]"
  refine ⟨":north[north17[base,store[e,e:k",R,?_,by decide,fun tail => rfl⟩
  cases role <;> decide

/-- The lead of a nonstore body: its characters before the first `{`, `B` or `F`. -/
def leadOf (body : String) : String :=
  String.ofList (body.toList.takeWhile (fun c => c != '{' && c != 'B' && c != 'F'))

/-- The rest of a nonstore body after `leadOf`. -/
def restOf (body : String) : String :=
  String.ofList (body.toList.dropWhile (fun c => c != '{' && c != 'B' && c != 'F'))

theorem body_split (body : String) : body = leadOf body ++ restOf body := by
  apply String.toList_injective
  simp only [leadOf, restOf, String.toList_append, String.toList_ofList,
    List.takeWhile_append_dropWhile]

/-- `even_nonStore` at the split `leadOf` / `restOf`. -/
theorem even_nonStore_auto {i : Nat} (ar : Nat) (km : Bool) (head : Head) (body : String)
    (hno : NoB (head.text ++ leadOf body))
    (hpar : ∀ tail, scanParity ((head.text ++ leadOf body).toList ++ tail) = some false) :
    EvenNode (Template.nonStore (i := i) ar km head body) :=
  even_nonStore ar km head body _ _ (body_split body) hno hpar

theorem original_even_parity_block1 : EvenTree evenTemplatesDescBlock1 := by
  simp only [evenTemplatesDescBlock1,EvenTree,true_and,and_true]
  repeat' apply And.intro
  all_goals first | exact even_store _ | exact even_nonStore_auto _ _ _ _ (by decide +kernel) (fun _ => by rfl)

theorem original_even_parity_block4 : EvenTree evenTemplatesDescBlock4 := by
  simp only [evenTemplatesDescBlock4,EvenTree,true_and,and_true]
  repeat' apply And.intro
  all_goals first | exact even_store _ | exact even_nonStore_auto _ _ _ _ (by decide +kernel) (fun _ => by rfl)

end Grammar

namespace Grammar

open Tile.Construction.Select.SpellInj

end Grammar

namespace Grammar

open Tile.Construction.Select.SpellInj

def keyedTail (parity : Bool) (key : Tile.Construction.Family.SelectKeyedRoute.Key)
    (p : Tile.Construction.Family.SelectKeyedRoute.Port) : String :=
  ":" ++ Tile.Construction.Family.SelectKeyedRoute.stem parity p ++ "#" ++
    Tile.Construction.Family.SelectKeyedRoute.keyName key

def resetStart : List Char → Bool
  | ':' :: 'r' :: 'e' :: 's' :: 'e' :: 't' :: '-' :: 's' :: _ => true
  | _ => false

end Grammar

end Tile.Construction.Odd.SlotReceiver


