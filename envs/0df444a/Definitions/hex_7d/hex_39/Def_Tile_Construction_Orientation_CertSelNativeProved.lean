-- Prove2me | Definitions.hex_7d.hex_39.Def_Tile_Construction_Orientation_CertSelNativeProved
-- name    : Tile_Construction_Orientation_CertSelNativeProved
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T03:43:45.418866+00:00
-- url     : https://prove2.me/theorems/7d392071-89bd-48bc-9140-1c08072d077f
-- title:
--   Tile.Construction.Orientation.CertSelNativeProved
-- statement:
--   The native SELECT certificate `CertSel` is inhabited (receiver image law, even renderer).
--
--   Definition layer of module `Tile.Construction.Orientation.CertSelNativeProved` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/CertSelNativeProved.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_82.hex_65.Def_Tile_Construction_Labels_SelExhaustion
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

namespace Tile.Construction.Orientation.CertSelNativeProved

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select

open Tile.Construction.Family.SelectSpelling (spell nativeSpell? evenTemplates stationNames keyNames stationStateNames stationPositiveQOrder)

open Tile.Construction.Select.StoreSpelling

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

open Tile.Construction.Select.CertNative (Checked X0 SelExhaustion)

open Tile.Construction.Labels.SelExhaustion (CL tab oddD σk DigitBF)

open Tile.Construction.Labels.BFNamespaceCensus (BFNs ForeignBF bfTails Stem Pre)

section Checks

/-- The four shapes. -/
def shapes4 : List (Bool × Bool) := [(false, false), (false, true), (true, false), (true, true)]

/-- The six duplicate template classes (`Tile.Construction.Select.Fibres.canon`). -/
def dupList : List ℕ := [226, 277, 233, 284, 234, 285]

/-- The written bit of the read-one shape carrying a duplicate class. -/
def dupBp (c : ℕ) : Bool := decide (c = 277 ∨ c = 284 ∨ c = 285)

/-- **One checked face**: exempt (parent or read guard), internal, the fork head face, or the
fork launch face. -/
def faceOK (b : Bool) (x : Slot) (e : Direction 3) : Bool :=
  match x.2.1.face e with
  | none => true
  | some (c, A) =>
      decide (nbr x.1 e = pos (-1) 1 0) || decide (nbr x.1 e = Data.readGuard b) ||
      decide (c ∈ intClasses) ||
      (decide (c = 37) && decide (A = [Sel.key]) && decide (e = yp)) ||
      (decide (c = 5) && decide (A = [Sel.t]) && decide (e = zp))

/-- `faceOK` on every face of every slot of the four shapes. -/
def faceCheck (D : Data) : Bool :=
  shapes4.all fun bb => (D.slots bb.1 bb.2).all fun x => (directions 3).all fun e =>
    faceOK bb.1 x e

/-- **The class constraints**: a duplicate class sits in the read-one shape of its written bit
with value `[s]`; class `4` never sits on `-z`. -/
def classOK (b bp : Bool) (κ : Kind) (e : Direction 3) : Bool :=
  match κ.face e with
  | none => true
  | some (c, A) =>
      (!(decide (c ∈ dupList)) || (b && decide (bp = dupBp c) && decide (A = [Sel.s]))) &&
      (decide (c ≠ 4) || decide (e ≠ zm))

/-- No extra carries a duplicate class. -/
def extraOK (v : PTile) (e : Direction 3) : Bool :=
  match v e with
  | none => true
  | some (c, _) => !(decide (c ∈ dupList))

def classCheck (D : Data) : Bool :=
  (shapes4.all fun bb => (D.slots bb.1 bb.2).all fun x => (directions 3).all fun e =>
    classOK bb.1 bb.2 x.2.1 e) &&
  (D.extras.all fun v => (directions 3).all fun e => extraOK v e)

/-- Every target state is `≥ 4`. -/
def optCheck (D : Data) : Bool := D.optTable.all fun l => l.all fun o => decide (4 ≤ o.2)

/-- Every read-one entry of the option table has exactly one option. -/
def readOneCheck (D : Data) : Bool :=
  allIdx (fun i l => decide (i % 2 = 0) || decide (l.length = 1)) 0 D.optTable

theorem tab_data (k : Fin 4) : (tab k).base.data = Tile.Construction.Family.Select.evenData k := by
  fin_cases k <;> rfl

end Checks

section Checked

/-- The three kinds of checked face label. -/
abbrev FaceKind (c : ℕ) (A : List Sel) (e : Direction 3) : Prop :=
  c ∈ intClasses ∨ (c = 37 ∧ A = [Sel.key] ∧ e = yp) ∨ (c = 5 ∧ A = [Sel.t] ∧ e = zp)

end Checked

section H023

end H023

section H1

end H1

section Strings

/-- The FAN reader-start tail (`Tile.Construction.Labels.BFNamespaceCensus.bfTails[4]`). -/
def lnE : String := ":north[north17[base,ln[e,e:kH.out,0]]]"

/-- The head of the two `ln` templates `4`, `6`. -/
def P4 : String := ":north[north17[base,ln[e,e:k"

/-- The trailing field `",D]]]"`, structured. -/
def fld (D : Char) : String := "," ++ (String.singleton D ++ "]]]")

/-- The heads of the internal classes other than `4`, `6`, `91`, `92`, `93`: `headsPE` without
the `ln[e` head. -/
def headsPE' : List (List Char) :=
  headsPE.filter fun h => decide (h ≠ nbChars ++ ['l', 'n', '[', 'e'])

/-- Every internal class but `4, 6, 91, 92, 93` has a `headsPE'` head. -/
def evenHeadCheck' : Bool :=
  intClasses.all fun c => decide (c ∈ [4, 6, 91, 92, 93]) ||
    match evenTemplates[c]? with
    | some e =>
      match Tile.Construction.Prefix.Q6ECodebook.asciiDecode e.2.2.toByteArray.data.toList with
      | some cs => headListOK headsPE' cs
      | none => false
    | none => false

end Strings

section Fan

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralGuide (Pt toward)

open Tile.Construction.Passes.Fan.Core (gateTile westTile)

/-- No face of `t` is a BF reader-start label. -/
def NoReader (t : PhysicalTile 3 Tile.Construction.Passes.Fan.Core.Label) : Prop :=
  ∀ (e : Direction 3) (q : Tile.Construction.Passes.Fan.Core.Parity), t e ≠ some (.bfReaderStart q)

/-- The outgoing port of a serial tile (`Tile.Construction.Passes.Fan.Route.serialTile`, verbatim). -/
def selPort (outPort : Option (Direction 3 × Tile.Construction.Passes.Fan.Core.Label)) (e : Direction 3) :
    Option Tile.Construction.Passes.Fan.Core.Label :=
  match outPort with
  | some (d, g) => if e = d then some g else none
  | none => none

end Fan

section H4

/-- **The concrete foreign predicate**: some non-CBP installed tile carries `ℓ` on face `d`. -/
def FBc (d : Direction 3) (ℓ : String) : Prop :=
  ∃ fam : Tile.Construction.Labels.Inventory.Fam, (∀ s, fam ≠ .cbp s) ∧
    ∃ i, (Tile.Construction.Labels.Inventory.r5Inventory.family fam).gen i d = some ℓ

end H4

section Assembly

variable {code : Tile.Simulation.CanonicalTargetCode 2} {hcode : code.Valid}

end Assembly

end Tile.Construction.Orientation.CertSelNativeProved


