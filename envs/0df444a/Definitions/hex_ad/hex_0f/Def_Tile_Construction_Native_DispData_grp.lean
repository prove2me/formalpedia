-- Prove2me | Definitions.hex_ad.hex_0f.Def_Tile_Construction_Native_DispData_grp
-- name    : Tile_Construction_Native_DispData_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T00:52:18.360152+00:00
-- url     : https://prove2.me/theorems/ad0f09c5-28da-4266-8fdd-7ca1a9b8fc4b
-- title:
--   Native.DispData and 7 more modules
-- statement:
--   Definition layer of 8 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Native.SelectClassifierSpelling`, `Tile.Construction.Native.SeedPrimrec`, `Tile.Construction.Native.RotatedRef`, `Tile.Construction.Native.SelectClassifierRowNames`, `Tile.Construction.Native.RetLaunch`, `Tile.Construction.Native.CommonRaceSourceDecoder`, `Tile.Construction.Native.SelectClassifier`, `Tile.Construction.Native.DispData`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Native/SelectClassifierSpelling.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Native/SeedPrimrec.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Native/RotatedRef.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Native/SelectClassifierRowNames.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Native/RetLaunch.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Native/CommonRaceSourceDecoder.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Native/SelectClassifier.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Native/DispData.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_a1.hex_47.Def_Tile_Construction_Platform_Platform_grp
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
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Aesop.Search.Queue
import Aesop.Tree.UnsafeQueue
import Batteries.Data.Fin.Lemmas
import Batteries.Data.MLList.Basic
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
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Computability.Partrec
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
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
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Result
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

-- source: Tile.Construction.Native.SelectClassifierSpelling
section

set_option autoImplicit false

namespace Tile.Construction.Native.SelectClassifier

/-- The four actual store classes normalize to these source templates.
Only the class-indexed template lookup is evaluated, not station names. -/
def storeTemplate (odd bp : Bool) : String :=
  if odd then
    if bp then "c43-r1-BF0:north[north17[base,store[o,o:k{0},0,1,o:k{1},sa-sa2]]]"
    else "c43-r1-BF0:north[north17[base,store[o,o:k{0},0,0,o:k{1},sa-sa2]]]"
  else
    if bp then "c43-r1-BF0:north[north17[base,store[e,e:k{0},0,1,e:k{1},sa-sb]]]"
    else "c43-r1-BF0:north[north17[base,store[e,e:k{0},0,0,e:k{1},sa-sb]]]"

/-- The source renderer with its four arrays supplied as parameters. This
private abstraction permits reduction of its control flow without exposing the
generated name arrays to equality-transport proofs. -/
def sourceRenderer (templates : Array (Nat × Bool × String))
    (privateLabels keyNames stationNames : Array String) (l : Nat × List Nat) :
    Option String := do
  if let some (arity, keyMode, template) := templates[l.1]? then
    let names := if keyMode then keyNames else stationNames
    match l.2, arity with
    | [], 0 => return template
    | [a], 1 =>
      let x ← names[a]?
      return template.replace "{0}" x
    | [a, b], 2 =>
      let x ← names[a]?
      let y ← names[b]?
      return (template.replace "{0}" x).replace "{1}" y
    | _, _ => none
  else if l.2.isEmpty then
    privateLabels[l.1 - templates.size]?
  else none

end Tile.Construction.Native.SelectClassifier



end

-- source: Tile.Construction.Native.SeedPrimrec
section

set_option autoImplicit false

namespace Tile.Construction.Native.SeedPrimrec

open Tile.Geometry Tile.Simulation

open Tile.Construction.Seed.Columns (Entry colTemplate)

open Tile.Construction.Seed.MacroSeedBranch (branchTemplates)

attribute [local irreducible] Tile.Construction.Model.Scale.widths
    Tile.Construction.Model.Scale.pitch Tile.Construction.Platform.Platform.tileIndex

def entryEquiv : Entry ≃ ℤ × ℤ × ℤ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × Bool × ℕ × Bool where
  toFun e := (e.x, e.y, e.z, e.c0, e.c1, e.c2, e.c3, e.c4, e.c5, e.route, e.pd, e.prev)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1,
    x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.1,
    x.2.2.2.2.2.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable Entry := Primcodable.ofEquiv _ entryEquiv

end Tile.Construction.Native.SeedPrimrec



end

-- source: Tile.Construction.Native.RotatedRef
section

set_option autoImplicit false

set_option linter.unusedSectionVars false

namespace Tile.Construction.Native.RotatedRef

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

noncomputable section

section Generic

variable {La Lb : Type} [DecidableEq La] [DecidableEq Lb]

/-- Unit-strength glue. -/
def unitGlue : GluePhysics Lb := ⟨fun _ => 1⟩

/-- **`f` carries the face relation of `S` to the turned face relation**, on the tiles of
`Dom`. -/
def FaceRel (S : System 3 La) (f : PhysicalTile 3 La → PhysicalTile 3 Lb)
    (σ : Direction 3 → Direction 3) (Dom : PhysicalTile 3 La → Prop) : Prop :=
  ∀ u, Dom u → ∀ e, ∀ t ∈ S.tileSet,
    (f t (σ e).opposite = f u (σ e) ∧ (f u (σ e)).isSome) ↔ (t e.opposite = u e ∧ (u e).isSome)

/-- **A face map**: faces turned by the permutation `σ`, labels renamed by `g`. -/
def faceMap (σ : Equiv.Perm (Direction 3)) (g : La → Lb) (t : PhysicalTile 3 La) :
    PhysicalTile 3 Lb :=
  fun d => (t (σ.symm d)).map g

/-- **The renaming is faithful across faces**: two labels of `S` that meet across a face of a
tile of `Dom` are equal once their spellings are. -/
def SpellFaithful (S : System 3 La) (g : La → Lb) (Dom : PhysicalTile 3 La → Prop) : Prop :=
  ∀ u, Dom u → ∀ e, ∀ t ∈ S.tileSet, (t e.opposite).map g = (u e).map g → t e.opposite = u e

end Generic

section Native

open Tile.Construction.Native.QT (rhoPow)

/-- The direction permutation of the turn `r`. -/
def dirR (r : ℕ) : Equiv.Perm (Direction 3) := Tile.Construction.Family.FrameAction.dirPerm
    (rhoPow (r % 4))

end Native

end

end Tile.Construction.Native.RotatedRef



end

-- source: Tile.Construction.Native.SelectClassifierRowNames
section

set_option autoImplicit false

namespace Tile.Construction.Native.SelectClassifier

open Tile.Construction.Select.Select

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

/-- Both state lookups of a numeric row use source CBP state grammar. -/
def RowNames (r : Row) : Prop :=
  ∃ s t : StateName,
    Tile.Construction.Family.SelectSpelling.stationNames[r.s]? = some s.text ∧
    Tile.Construction.Family.SelectSpelling.stationNames[r.t]? = some t.text

end Tile.Construction.Native.SelectClassifier



end

-- source: Tile.Construction.Native.RetLaunch
section

set_option autoImplicit false

namespace Tile.Construction.Native.RetLaunch

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.ATAM.R5Service (Macro Side Tile3)

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Prefix.ReaderChainJoin (DeliveredInput)

/-- The chosen first native RET tile above a winning claim: the RACE55 semantic
role `start 0`, installed in the frozen outer frame. -/
def startTile (frame side : Fin 4) : Tile3 String :=
  Tile.Construction.Frames.Frozen.tile frame (Tile.Construction.Race.Race55Source.stringFamily.gen
      (side, .start 0))

end Tile.Construction.Native.RetLaunch



end

-- source: Tile.Construction.Native.CommonRaceSourceDecoder
section

set_option autoImplicit false

namespace Tile.Construction.Native.CommonRaceSourceDecoder

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Native.CommonDecoder

/-- The source-owned claim role after its one installed-frame transformation. -/
def framedClaim (frame side : Fin 4) : PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile frame (Tile.Construction.Race.Race55Source.claimTile side)

end Tile.Construction.Native.CommonRaceSourceDecoder



end

-- source: Tile.Construction.Native.SelectClassifier
section

set_option autoImplicit false

namespace Tile.Construction.Native.SelectClassifier

open Tile.ATAM

open Tile.Construction.Select.Select

/-- Unmodified source data; the odd commit kind is transformed separately. -/
def selectData (d : Fin 4) (odd : Bool) : Data :=
  if odd then Tile.Construction.Family.Select.oddData d else
                  Tile.Construction.Family.Select.evenData d

/-- Actual read-zero commit kind, after the odd source elbow rewrite. -/
def commitKind (d : Fin 4) (odd bp : Bool) : Kind :=
  if odd then Tile.Construction.Passes.Cbp.Elbow.saKind ((selectData d odd).choiceKind false bp)
  else (selectData d odd).choiceKind false bp

/-- Source commit tile with the row's source and target parameters. -/
def commitTile (d : Fin 4) (odd bp : Bool) (r : Row) : PTile :=
  (selectData d odd).tile (commitKind d odd bp) r

/-- Renderer used by the installed source station family. -/
def renderSelect (d : Fin 4) (odd : Bool) (t : PTile) : TileType 3 (GluePort String) :=
  Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex d)
    (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell d (odd, l)) t)

/-- A physical commit source leaf, admitting both installed parities. -/
def renderedCommit (d : Fin 4) (odd bp : Bool) (r : Row) : TileType 3 (GluePort String) :=
  renderSelect d odd (commitTile d odd bp r)

/-- The source store class on the upward face after the elbow rewrite. -/
def storeClass (odd bp : Bool) : Nat :=
  if odd then (if bp then 194 else 116) else (if bp then 184 else 112)

end Tile.Construction.Native.SelectClassifier



end

-- source: Tile.Construction.Native.DispData
section

set_option autoImplicit false

set_option quotPrecheck false

namespace Tile.Construction.Native.DispData

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro)

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Passes.Fan.Core (Bay)

open Tile.Construction.Passes.Fan.Route (headPoints segmentPiece)

open Tile.Construction.Passes.Fan.HeadSegments (headPositionNat)

open Tile.Construction.Passes.Fan.HeadForkSteps (gatePosition)

open Tile.Construction.Passes.Fan.LowerWestRoute (lowerWestRoute)

noncomputable section

abbrev FTile := PhysicalTile 3 Tile.Construction.Passes.Fup.PieceGenerated.Label

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}

abbrev CodeData :=
  R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode

variable {D : CodeData (code := code) (hcode := hcode)}



end

end DispData

end Native

end Construction

end Tile

end


