-- Prove2me | solution 1 for Tile.Construction.Orientation.Fan.hinOK
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-27T23:00:31.11581+00:00
-- url     : https://prove2.me/submissions/16050c50-8222-4268-9141-887241021860

import Definitions.hex_e7.hex_d1.Def_Tile_Construction_Orientation_RaceRet
import Definitions.hex_49.hex_c6.Def_Tile_Construction_Orientation_Fan
import Definitions.hex_41.hex_8a.Def_Tile_Construction_Orientation_Projection_grp
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Mathlib.Data.String.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.DeriveFintype
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Core
import Init.Data.Char.Basic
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
import Init.Prelude
import Init.System.IO
import Lean.Elab.DocString.Builtin
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Std.Data.String.ToNat
import Init.Data.Nat.Lemmas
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
import Init.Data.Option.Basic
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
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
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
import Mathlib.Computability.Primrec.List
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finite.Defs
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
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Directed
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Fin.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.GaloisConnection.Defs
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
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
import Lean
import Lean.Elab.Tactic.Omega
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Multiset.Fold
import Mathlib.Logic.Nonempty
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.Disjoint
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Nat
import Mathlib.Tactic.Tauto
import Lean.Elab.Tactic
import Definitions.hex_aa.hex_d1.Def_Tile_Construction_Passes_Fan_SpellInj
import Batteries.Tactic.OpenPrivate

open private IsValidSearchFrom.splitFromSteps_eq_extend_split from Init.Data.String.Lemmas.Pattern.Split.Basic

open private splitFromSteps from Init.Data.String.Lemmas.Pattern.Split.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.constructorNameAsVariable false

-- source: Tile.Construction.Labels.StringReplaceCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Labels.StringReplaceCertificate

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

theorem slice_concat {s : Slice} (p q r : s.Pos) (hpq : p ≤ q) (hqr : q ≤ r) :
    (s.slice p q hpq).copy ++ (s.slice q r hqr).copy =
      (s.slice p r (Std.le_trans hpq hqr)).copy := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append, Slice.toByteArray_copy_slice]
  exact (ByteArray.extract_eq_extract_append_extract q.offset.byteIdx hpq hqr).symm

theorem split_ne_nil {s : Slice} (p : s.Pos) (steps : List (SearchStep s)) :
    splitFromSteps p steps ≠ [] := by
  induction steps generalizing p with
  | nil => simp [splitFromSteps]
  | cons step steps ih => cases step <;> simp [splitFromSteps, ih]

/-- The rendered split list agrees with the certificate output, with an
initial unchanged interval retained explicitly. -/
theorem intercalate_split {s : Slice} {pattern : String} {p : s.Pos}
    {steps : List (SearchStep s)} (valid : IsValidSearchFrom pattern p steps)
    (replacement : String) (first : s.Pos) (hle : first ≤ p) :
    String.intercalate replacement ((splitFromSteps first steps).map (fun x => x.toSlice.copy)) =
      (s.slice first p hle).copy ++ output replacement steps := by
  induction valid generalizing first with
  | endPos => simp [splitFromSteps, output]
  | @matched steps p q hm hv ih =>
    simp only [splitFromSteps, List.map_cons]
    rw [String.intercalate_cons_of_ne_nil (by simpa using split_ne_nil q steps)]
    rw [ih q (Std.le_refl _)]
    simp [output, chunk, String.append_assoc, Slice.subslice!_eq_subslice hle]
  | @mismatched steps p q hpq hn hv ih =>
    rw [show splitFromSteps first (.rejected p q :: steps) = splitFromSteps first steps from rfl]
    rw [ih first (Std.le_trans hle (Std.le_of_lt hpq))]
    simp only [output, List.map_cons, List.foldr_cons, chunk]
    rw [← Slice.slice_eq_slice! (h := Std.le_of_lt hpq), ← String.append_assoc,
      slice_concat first p q hle (Std.le_of_lt hpq)]

theorem fold_chunks {s : Slice} (replacement acc : String) (steps : List (SearchStep s)) :
    steps.foldl (fun a step => a ++ chunk replacement step) acc = acc ++
        output replacement steps := by
  induction steps generalizing acc with
  | nil => simp [output]
  | cons step steps ih => simp [List.foldl_cons, ih, output, String.append_assoc]

/-- Any valid grouped-interval search certificate computes the actual library
replacement. This uses the searcher's semantic contract, not its implementation. -/
theorem replace_of_certificate (s pattern replacement : String) (hp : pattern ≠ "")
    (steps : List (SearchStep s.toSlice))
    (valid : IsValidSearchFrom pattern s.toSlice.startPos steps) :
    s.replace pattern replacement = output replacement steps := by
  letI := ForwardStringSearcher.lawfulToForwardSearcherModel hp
  letI := ForwardStringSearcher.strictPatternModel hp
  have actual : IsValidSearchFrom pattern s.toSlice.startPos
      (ToForwardSearcher.toSearcher pattern s.toSlice).toList :=
    LawfulToForwardSearcherModel.isValidSearchFrom_toList s.toSlice
  have same : splitFromSteps s.toSlice.startPos
      (ToForwardSearcher.toSearcher pattern s.toSlice).toList =
      splitFromSteps s.toSlice.startPos steps := by
    rw [IsValidSearchFrom.splitFromSteps_eq_extend_split pattern _ _ _ (Std.le_refl _)
        (by intro p h h'; exact False.elim ((Std.not_lt_of_ge h) h')) actual,
      IsValidSearchFrom.splitFromSteps_eq_extend_split pattern _ _ _ (Std.le_refl _)
        (by intro p h h'; exact False.elim ((Std.not_lt_of_ge h) h')) valid]
  have houtput := congrArg
    (fun xs => String.intercalate replacement (xs.map (fun x => x.toSlice.copy))) same
  rw [intercalate_split actual replacement _ (Std.le_refl _),
    intercalate_split valid replacement _ (Std.le_refl _)] at houtput
  simp only [Slice.copy_slice_self, String.empty_append] at houtput
  unfold String.replace String.Slice.replace
  rw [← Std.Iter.foldl_toList]
  change _ = output replacement steps
  trans (ToForwardSearcher.toSearcher pattern s.toSlice).toList.foldl
    (fun a step => a ++ chunk replacement step) ""
  · congr 1
    funext a step
    cases step <;> simp [chunk, String.ToSlice.toSlice]
  · rw [fold_chunks, String.empty_append, houtput]

end Tile.Construction.Labels.StringReplaceCertificate



end

-- source: Tile.Construction.Seed.ColumnsTdnGenerated
section

set_option autoImplicit false

namespace Tile.Construction.Seed.ColumnsTdn

open Tile.Construction.Seed.Columns

theorem portCode_name : labelName[portCode]? = some "c43-r1-north[north17[base,lo[o,o:kQ6SER.HEAD,3]]]" := by decide

end Tile.Construction.Seed.ColumnsTdn



end

-- source: Tile.Construction.Passes.Fan.Station
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralReader

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

end Tile.Construction.Passes.Fan.StructuralReader

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

end Tile.Construction.Passes.Fan.StructuralGuide

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralMachine

end Tile.Construction.Passes.Fan.StructuralExcursion

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralStore

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

end Tile.Construction.Passes.Fan.StructuralStore

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralGuide

end Tile.Construction.Passes.Fan.StructuralReturn

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Station

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.StructuralReader

/-- A station stock tile is exactly the image of one source path role. This
keeps deliberate duplicate types as one physical stock member. -/
theorem mem_stationFamily_stock_iff (t : PhysicalTile 3 Label) :
    t ∈ stationFamily.stock ↔
      ∃ (p : Parity) (s : State) (b : Bool) (q : Position 3),
        (q, t) ∈ stationPiece p s b := by
  constructor
  · intro ht
    obtain ⟨⟨⟨p, s, b⟩, i⟩, hi⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change ((stationPiece p s b)[i.val]'i.isLt).2 = t at hi
    refine ⟨p, s, b, ((stationPiece p s b)[i.val]'i.isLt).1, ?_⟩
    have hmem : (stationPiece p s b)[i.val]'i.isLt ∈ stationPiece p s b :=
      List.getElem_mem i.isLt
    have hpair : (stationPiece p s b)[i.val]'i.isLt =
        (((stationPiece p s b)[i.val]'i.isLt).1, t) := Prod.ext rfl hi
    rw [← hpair]
    exact hmem
  · rintro ⟨p, s, b, q, hmem⟩
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
    apply Tile.Construction.Family.Family.mem_stock.mpr
    refine ⟨⟨(p, s, b), ⟨j, hj⟩⟩, ?_⟩
    change ((stationPiece p s b)[j]'hj).2 = t
    exact congrArg Prod.snd hget

end Tile.Construction.Passes.Fan.Station



end

-- source: Tile.Construction.Family.OwnedFrameTurn
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFrame

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Frames.Frozen

theorem tile_face (j : Fin 4) (t : PhysicalTile 3 String) (e : Direction 3) :
    tile j t (turnJ j e) = (t e).map (label j) := by
  change (t ((turnJ j).symm ((turnJ j) e))).map (label j) = _
  rw [Equiv.symm_apply_apply]

end Tile.Construction.Family.OwnedFrame



end

-- source: Tile.Construction.Select.StoreSpelling
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

section Replace

theorem NoByte.append {b : UInt8} {x y : String} (hx : NoByte b x) (hy : NoByte b y) :
    NoByte b (x ++ y) := by
  intro i hi
  simp only [String.toByteArray_append] at hi ⊢
  by_cases h : i < x.toByteArray.size
  · rw [ByteArray.getElem_append_left h]
    exact hx i h
  · rw [ByteArray.getElem_append_right (by omega)]
    exact hy _ (by rw [ByteArray.size_append] at hi; omega)

/-- A string avoiding the first byte of `pat` admits no start of `pat`. -/
theorem noStartIn_of_noByte {p pat : String} (h0 : 0 < pat.toByteArray.size)
    (hp : NoByte (pat.toByteArray[0]'h0) p) : NoStartIn p pat := by
  intro q hq
  refine ⟨0, h0, by omega, ?_⟩
  rw [getElem?_pos p.toByteArray _ (by omega), getElem?_pos pat.toByteArray _ h0]
  intro he
  exact hp q hq (Option.some.inj he)

end Replace

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Labels.ReplaceChunks
section

set_option autoImplicit false

namespace Tile.Construction.Labels.ReplaceChunks

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

open Tile.Construction.Select.StoreSpelling (NoStartIn)

theorem concat_cons (c : String) (cs : List String) : concat (c :: cs) = c ++ concat cs := rfl

theorem concat_nil : concat [] = "" := rfl

theorem slice_concat (s : Slice) (a b c : s.Pos) (hab : a ≤ b) (hbc : b ≤ c) :
    (s.slice a b hab).copy ++ (s.slice b c hbc).copy =
      (s.slice a c (Std.le_trans hab hbc)).copy := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append, Slice.toByteArray_copy_slice]
  exact (ByteArray.extract_eq_extract_append_extract b.offset.byteIdx hab hbc).symm

/-- No match of `pat` starts in `[lo, lo + |p|)` of `s` when those bytes are `p`. -/
theorem noMatch_of_noStartIn (pat : String) (hpat : pat ≠ "") (s : Slice)
    (p : String) (lo : Nat) (hn : NoStartIn p pat)
    (hbytes : ∀ i, i < p.toByteArray.size → s.copy.toByteArray[lo + i]? = p.toByteArray[i]?)
    (q : s.Pos) (hlo : lo ≤ q.offset.byteIdx) (hhi : q.offset.byteIdx < lo + p.toByteArray.size) :
    ¬ MatchesAt pat q := by
  intro hm
  obtain ⟨hlen, hb⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hm
  obtain ⟨k, hk, hqk, hne⟩ := hn (q.offset.byteIdx - lo) (by omega)
  have hz := hb k hk
  apply hne
  have h1 := hbytes (q.offset.byteIdx - lo + k) hqk
  have he : lo + (q.offset.byteIdx - lo + k) = q.offset.byteIdx + k := by omega
  rw [he] at h1
  rw [← h1, getElem?_pos pat.toByteArray _ hk, hz]
  exact getElem?_pos s.copy.toByteArray _ (by omega)

/-- The bytes between two adjacent split points are the middle chunk. -/
theorem middle_copy (s : Slice) {A c T : String} (h : s.copy = A ++ (c ++ T))
    (h' : s.copy = (A ++ c) ++ T) (hle : Slice.Pos.ofEqAppend h ≤ Slice.Pos.ofEqAppend h') :
    (s.slice (Slice.Pos.ofEqAppend h) (Slice.Pos.ofEqAppend h') hle).copy = c := by
  have hh := slice_concat s s.startPos (Slice.Pos.ofEqAppend h) (Slice.Pos.ofEqAppend h')
    (Slice.Pos.startPos_le _) hle
  rw [Slice.slice_startPos, Slice.slice_startPos,
    (Slice.Pos.splits_ofEqAppend h').copy_sliceTo_eq,
    (Slice.Pos.splits_ofEqAppend h).copy_sliceTo_eq] at hh
  exact (String.append_right_inj A).mp hh

/-- The search certificate from the split point after `A`. -/
theorem steps_exist (pat r : String) (hpat : pat ≠ "") (s : Slice) :
    ∀ (cs : List String) (A : String) (h : s.copy = A ++ concat cs), (∀ c ∈ cs, Chunk pat c) →
      ∃ steps, IsValidSearchFrom pat (Slice.Pos.ofEqAppend h) steps ∧
        output r steps = render pat r cs
  | [], A, h, _ => by
      have he : Slice.Pos.ofEqAppend h = s.endPos :=
        (Slice.Pos.splits_ofEqAppend h).eq_endPos_iff.mpr rfl
      refine ⟨[], ?_, rfl⟩
      rw [he]
      exact .endPos
  | c :: cs, A, h, hc => by
      have h' : s.copy = (A ++ c) ++ concat cs := by
        rw [h, concat_cons, String.append_assoc]
      obtain ⟨steps, hv, ho⟩ := steps_exist pat r hpat s cs (A ++ c) h'
        (fun x hx => hc x (List.mem_cons_of_mem _ hx))
      have hle : Slice.Pos.ofEqAppend h ≤ Slice.Pos.ofEqAppend h' := by
        change A.utf8ByteSize ≤ (A ++ c).utf8ByteSize
        simp
      have hmid := middle_copy s h h' hle
      by_cases hcp : c = pat
      · refine ⟨.matched (Slice.Pos.ofEqAppend h) (Slice.Pos.ofEqAppend h') :: steps,
          .matched ?_ hv, ?_⟩
        · apply ForwardStringSearcher.isLongestMatchAt_iff_splits.mpr
          refine ⟨A, concat cs, ?_, ?_⟩
          · rw [← hcp]; exact Slice.Pos.splits_ofEqAppend h
          · rw [← hcp]; exact Slice.Pos.splits_ofEqAppend h'
        · simp only [output, List.map_cons, List.foldr_cons, chunk] at ho ⊢
          rw [ho]
          simp only [render, List.map_cons, concat_cons, if_pos hcp]
      · have hc' : 0 < c.utf8ByteSize ∧ NoStartIn c pat :=
          (hc c (List.mem_cons_self ..)).resolve_left hcp
        have hlt : Slice.Pos.ofEqAppend h < Slice.Pos.ofEqAppend h' := by
          change A.utf8ByteSize < (A ++ c).utf8ByteSize
          simp only [String.utf8ByteSize_append]
          omega
        have key : s.copy.toByteArray = A.toByteArray ++ (c.toByteArray ++
            (concat cs).toByteArray) := by
          rw [h, concat_cons, String.toByteArray_append, String.toByteArray_append]
        refine ⟨.rejected (Slice.Pos.ofEqAppend h) (Slice.Pos.ofEqAppend h') :: steps,
          .mismatched hlt ?_ hv, ?_⟩
        · intro q hq hq'
          have hq1 : A.toByteArray.size ≤ q.offset.byteIdx := hq
          have hq2 : q.offset.byteIdx < A.toByteArray.size + c.toByteArray.size := by
            have : q.offset.byteIdx < (A ++ c).utf8ByteSize := hq'
            simp only [String.utf8ByteSize_append, String.size_toByteArray] at this ⊢
            omega
          apply noMatch_of_noStartIn pat hpat s c _ hc'.2 _ q hq1 hq2
          intro i hi
          rw [key, getElem?_pos (A.toByteArray ++ (c.toByteArray ++ (concat cs).toByteArray)) _
              (by simp only [ByteArray.size_append]; omega),
            getElem?_pos c.toByteArray i hi,
            ByteArray.getElem_append_right (by omega),
            ByteArray.getElem_append_left (by omega)]
          congr 2
          omega
        · have hs : (s.slice! (Slice.Pos.ofEqAppend h) (Slice.Pos.ofEqAppend h')).copy = c := by
            rw [← Slice.slice_eq_slice! (h := hle)]
            exact hmid
          simp only [output, List.map_cons, List.foldr_cons, chunk] at ho ⊢
          rw [ho, hs]
          simp only [render, List.map_cons, concat_cons, if_neg hcp]

/-- **Chunkwise replacement.** -/
theorem replace_chunks (pat r : String) (hpat : pat ≠ "") (cs : List String)
    (hcs : ∀ c ∈ cs, Chunk pat c) :
    (concat cs).replace pat r = render pat r cs := by
  let s := (concat cs).toSlice
  have h0 : s.copy = "" ++ concat cs := by
    rw [String.empty_append]
    exact String.copy_toSlice
  obtain ⟨steps, hv, ho⟩ := steps_exist pat r hpat s cs "" h0 hcs
  have hst : Slice.Pos.ofEqAppend h0 = s.startPos :=
    (Slice.Pos.splits_ofEqAppend h0).eq_startPos_iff.mpr rfl
  rw [hst] at hv
  rw [replace_of_certificate (concat cs) pat r hpat steps hv, ho]

end Tile.Construction.Labels.ReplaceChunks



end

-- source: Tile.Construction.Passes.Fan.Orientation
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Orientation

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralGuide (Pt toward guidePoints sourcePoint)

open Tile.Construction.Passes.Fan.StructuralStore (tile2)

theorem tile2_oriented (d₁ : Direction 3) (g₁ : Label) (d₂ : Direction 3) (g₂ : Label)
    (h₁ : recv g₁ = d₁) (h₂ : d₂ = (recv g₂).opposite) : Oriented (tile2 d₁ g₁ d₂ g₂) d₁ := by
  refine ⟨⟨g₁, by simp [tile2], h₁⟩, ?_⟩
  intro d g hd h
  unfold tile2 at h
  rw [if_neg hd] at h
  split_ifs at h with h2
  · cases h; exact h2.trans h₂

theorem tile3_oriented (d₁ : Direction 3) (g₁ : Label) (d₂ : Direction 3) (g₂ : Label)
    (d₃ : Direction 3) (g₃ : Label) (h₁ : recv g₁ = d₁) (h₂ : d₂ = (recv g₂).opposite)
    (h₃ : d₃ = (recv g₃).opposite) : Oriented (tile3 d₁ g₁ d₂ g₂ d₃ g₃) d₁ := by
  refine ⟨⟨g₁, by simp [tile3], h₁⟩, ?_⟩
  intro d g hd h
  unfold tile3 at h
  rw [if_neg hd] at h
  split_ifs at h with h2 h3
  · cases h; exact h2.trans h₂
  · cases h; exact h3.trans h₃

/-- A patch that keeps the receiving face receiving and only adds sending faces. -/
theorem patch_oriented {t t' : PhysicalTile 3 Label} {d0 : Direction 3} (ht : Oriented t d0)
    (h0 : ∃ g, t' d0 = some g ∧ recv g = d0)
    (h : ∀ d g, d ≠ d0 → t' d = some g → t' d = t d ∨ d = (recv g).opposite) :
    Oriented t' d0 := by
  refine ⟨h0, fun d g hd hg => ?_⟩
  rcases h d g hd hg with he | he
  · exact ht.2 d g hd (he ▸ hg)
  · exact he

theorem anti_of {xs : List Pt} (h : antiB xs = true) (i : Nat) (hi : i + 1 < xs.length) :
    toward (ptD xs i) (ptD xs (i + 1)) = (edgeRecv xs i).opposite := by
  unfold antiB at h
  have := List.all_eq_true.mp h i (List.mem_range.mpr (by omega))
  exact of_decide_eq_true this

theorem ptD_eq (xs : List Pt) (i : Nat) (hi : i < xs.length) : ptD xs i = xs[i] := by
  unfold ptD
  rw [List.getD_eq_getElem]

open Tile.Construction.Passes.Fan.Route (serialTile point prior tailPoints lowerPoints headPoints headTile forkBay tailForkTile middleForkTile)

theorem point_eq (xs : List Pt) (i : Fin xs.length) : point xs i = ptD xs i.val :=
  (ptD_eq xs i.val i.isLt).symm

/-- **Every serial row is oriented at the face toward its predecessor.** -/
theorem serial_oriented (xs : List Pt) (producer : Pt) (incoming : Label)
    (edge : Nat → Label) (finalPort : Option (Direction 3 × Label)) (i : Fin xs.length)
    (hanti : antiB xs = true)
    (hin0 : recv incoming = toward (ptD xs 0) producer)
    (hedge : ∀ k, recv (edge k) = edgeRecv xs k)
    (hfin : ∀ d g, finalPort = some (d, g) → d = (recv g).opposite) :
    Oriented (serialTile xs producer incoming edge finalPort i)
      (toward (point xs i) (prior xs producer i)) := by
  constructor
  · refine ⟨if i.val = 0 then incoming else edge (i.val - 1), by simp [serialTile], ?_⟩
    by_cases h0 : i.val = 0
    · rw [if_pos h0, hin0, point_eq, h0]
      simp [prior, h0]
    · rw [if_neg h0, hedge, point_eq]
      have hp : prior xs producer i = ptD xs (i.val - 1) := by
        simp only [prior, if_neg h0]
        exact point_eq xs _
      rw [hp, edgeRecv, Nat.sub_add_cancel (by omega)]
  · intro d g hd h
    simp only [serialTile] at h
    rw [if_neg hd] at h
    split at h
    · rename_i hout
      split at hout
      · rename_i hlt
        cases hout
        split_ifs at h with hd2
        cases h
        rw [hd2, hedge, point_eq, point_eq]
        exact anti_of hanti i.val hlt
      · split_ifs at h with hd2
        cases h
        exact hd2.trans (hfin _ _ hout)
    · simp at h

theorem antiB_tail : antiB (tailPoints 31) = true := by decide +kernel

theorem antiB_lower (first : Bool) : antiB (lowerPoints first 31) = true := by
  cases first <;> decide +kernel

theorem antiB_head : antiB (headPoints (-1)) = true := by decide +kernel

theorem tail_in0 : toward (ptD (tailPoints 31) 0) (31, 1, 0) = ym := by decide +kernel

theorem lower_in0 (first : Bool) : toward (ptD (lowerPoints first 31) 0) (31, 8, 5) = zp := by
  cases first <;> decide +kernel

theorem head_in0 : toward (ptD (headPoints (-1)) 0) (-1, 8, 5) = zm := by decide +kernel

theorem headBayB_true : headBayB = true := by decide +kernel

open Tile.Construction.Passes.Fan.StructuralRouteRoles (Role roleTile)

theorem head_oriented (p : Parity) (i : Fin (headPoints (-1)).length) :
    Oriented (headTile p (-1) i)
      (toward (point (headPoints (-1)) i) (prior (headPoints (-1)) (-1, 8, 5) i)) := by
  have hb := serial_oriented (headPoints (-1)) (-1, 8, 5) (.route p .upperStart)
    (fun k => .route p (.headEdge k)) none i antiB_head (by rw [head_in0]; rfl)
    (fun _ => rfl) (by intro d g h; cases h)
  have hbay : ∀ k, forkBay (-1) (point (headPoints (-1)) i) = some k →
      toward (point (headPoints (-1)) i) (prior (headPoints (-1)) (-1, 8, 5) i) ≠ zp := by
    intro k hk
    have h := List.all_eq_true.mp headBayB_true i.val (List.mem_range.mpr i.isLt)
    rw [point_eq] at hk ⊢
    rw [hk] at h
    have hp : prior (headPoints (-1)) (-1, 8, 5) i =
        (if i.val = 0 then (-1, 8, 5) else ptD (headPoints (-1)) (i.val - 1)) := by
      unfold prior
      split_ifs
      · rfl
      · exact point_eq _ _
    rw [hp]
    exact of_decide_eq_true h
  apply patch_oriented hb
  · obtain ⟨g, hg, hr⟩ := hb.1
    refine ⟨g, ?_, hr⟩
    simp only [headTile]
    split_ifs with hz
    · split
      · rename_i k hk
        exact absurd hz (hbay k hk)
      · exact hg
    · exact hg
  · intro d g _ h
    simp only [headTile] at h ⊢
    split_ifs at h ⊢ with hz
    · split at h
      · cases h; right; rw [hz]; rfl
      · left; rfl
    · left; rfl

/-- **Every release-route role is oriented.** -/
theorem role_oriented (p : Parity) (r : Role) : ∃ d0, Oriented (roleTile p r) d0 := by
  cases r with
  | tail i =>
      exact ⟨_, serial_oriented (tailPoints 31) (31, 1, 0) (.resetStart p .live)
        (fun k => .route p (.tailEdge k)) (some (xm, .route p .tailFork)) i antiB_tail
        (by rw [tail_in0]; rfl) (fun _ => rfl)
        (by intro d g h; cases h; rfl)⟩
  | tailFork =>
      refine ⟨xp, ?_⟩
      have : roleTile p .tailFork = tile3 xp (.route p .tailFork) zm (.route p (.lowerStart true))
          zp (.route p .upperStart) := rfl
      rw [this]
      exact tile3_oriented _ _ _ _ _ _ rfl rfl rfl
  | lowerFirst i =>
      exact ⟨_, serial_oriented (lowerPoints true 31) (31, 8, 5) (.route p (.lowerStart true))
        (fun k => .route p (.lowerEdge true k)) (some (xm, .west p .entrance)) i (antiB_lower true)
        (by rw [lower_in0]; rfl) (fun _ => rfl)
        (by intro d g h; cases h; rfl)⟩
  | lowerMiddle i =>
      exact ⟨_, serial_oriented (lowerPoints false 31) (31, 8, 5) (.route p (.lowerStart false))
        (fun k => .route p (.lowerEdge false k)) (some (xm, .west p .entrance)) i
        (antiB_lower false) (by rw [lower_in0]; rfl) (fun _ => rfl)
        (by intro d g h; cases h; rfl)⟩
  | west i =>
      refine ⟨xp, ?_⟩
      have : roleTile p (.west i) = tile2 xp (.west p (westIncoming i)) xm
          (.west p (westOutgoing i)) := rfl
      rw [this]
      exact tile2_oriented _ _ _ _ rfl rfl
  | middleFork =>
      refine ⟨xp, ?_⟩
      have : roleTile p .middleFork = tile3 xp (.west p .arrive) zm (.route p (.lowerStart false))
          zp (.route p .upperStart) := rfl
      rw [this]
      exact tile3_oriented _ _ _ _ _ _ rfl rfl rfl
  | head i => exact ⟨_, head_oriented p i⟩
  | gate bay =>
      refine ⟨zm, ?_⟩
      have : roleTile p (.gate bay) = tile2 zm (.gateWire p bay) zp (.bfLaunch (!p)) := rfl
      rw [this]
      exact tile2_oriented _ _ _ _ rfl rfl

section Station

open Tile.Construction.Passes.Fan.StructuralReader (readerTile readerPiece)

open Tile.Construction.Passes.Fan.StructuralGuide (guideTile guidePiece thisPoint prevPoint nextPoint)

open Tile.Construction.Passes.Fan.Station

theorem reader_oriented (p : Parity) (s : State) (b : Bool)
    (r : Tile.Construction.Passes.Fan.StructuralReader.Role) : ∃ d0,
        Oriented (readerTile p s b r) d0 := by
  cases r with
  | lu => exact ⟨zm, tile2_oriented zm (.north (.lo p s 3)) xp (.north (.ln p s 0)) rfl rfl⟩
  | ln => exact ⟨xm, tile2_oriented xm (.north (.ln p s 0)) xp (.north (.ln p s 1)) rfl rfl⟩
  | pb => exact ⟨xm, tile2_oriented xm (.north (.ln p s 1)) zm (.north (.bi p s)) rfl rfl⟩
  | bl => exact ⟨zp, tile2_oriented zp (.north (.bi p s)) xp (.north (.cp p s)) rfl rfl⟩
  | en => exact ⟨xm, tile3_oriented xm (.north (.cp p s)) ym (.north (.branch p s false))
      yp (.north (.branch p s true)) rfl rfl rfl⟩
  | branch =>
      cases b
      · exact ⟨yp, tile2_oriented yp (.north (.branch p s false)) xm (.north (.q p s false))
          rfl rfl⟩
      · exact ⟨ym, tile2_oriented ym (.north (.branch p s true)) xm (.north (.q p s true))
          rfl rfl⟩
  | branchBack =>
      cases b
      · exact ⟨xp, tile2_oriented xp (.north (.q p s false)) ym (.north (.d p s false)) rfl rfl⟩
      · exact ⟨xp, tile2_oriented xp (.north (.q p s true)) yp (.north (.d p s true)) rfl rfl⟩
  | branchLow =>
      cases b
      · exact ⟨yp, tile2_oriented yp (.north (.d p s false)) xm (.north (.sa p s false)) rfl rfl⟩
      · exact ⟨ym, tile2_oriented ym (.north (.d p s true)) xm (.north (.sa p s true)) rfl rfl⟩

theorem readerPiece_oriented (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ readerPiece p s b, ∃ d0, Oriented x.2 d0 := by
  intro x hx
  obtain ⟨r, -, rfl⟩ := List.mem_map.mp hx
  exact reader_oriented p s b r

theorem guideB_true : guideB = true := by decide +kernel

theorem recv_guide (p : Parity) (q : State) (g : GuidePort) :
    recv (.guide p q g) = recv (.guide false .dead g) := by
  cases g <;> rfl

theorem guide_oriented (p : Parity) (q : State) (i : Fin 63) :
    Oriented (guideTile p q i) (toward (thisPoint i) (prevPoint i)) := by
  have h := List.all_eq_true.mp guideB_true i (List.mem_finRange i)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have ht : guideTile p q i = tile2 (toward (thisPoint i) (prevPoint i))
      (.guide p q (Tile.Construction.Passes.Fan.StructuralGuide.incoming i))
          (toward (thisPoint i) (nextPoint i))
      (.guide p q (Tile.Construction.Passes.Fan.StructuralGuide.outgoing i)) := rfl
  rw [ht]
  exact tile2_oriented _ _ _ _ (by rw [recv_guide]; exact h.1.symm) (by rw [recv_guide]; exact h.2)

theorem guidePiece_oriented (p : Parity) (q : State) :
    ∀ x ∈ guidePiece p q, ∃ d0, Oriented x.2 d0 := by
  intro x hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
  exact ⟨_, guide_oriented p q i⟩

theorem recv_exc (p : Parity) (s : State) (b : Bool) (g : ExcursionPort) :
    recv (.excursion p s b g) = recvExc (output s b) g := by
  cases g <;> rfl

theorem excB_true : ∀ w, excB w = true := by decide +kernel

theorem exc_oriented (p : Parity) (s : State) (b : Bool)
    (i : Fin (Tile.Construction.Passes.Fan.StructuralExcursion.excursionPoints
        (output s b)).length) :
    ∃ d0, Oriented (Tile.Construction.Passes.Fan.StructuralExcursion.excursionTile p s b i) d0 := by
  have h := List.all_eq_true.mp (excB_true (output s b)) i (List.mem_finRange i)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨toward (Tile.Construction.Passes.Fan.StructuralExcursion.excursionPoint (output s b) i)
    (Tile.Construction.Passes.Fan.StructuralExcursion.predecessor (output s b) i), ?_⟩
  have ht : Tile.Construction.Passes.Fan.StructuralExcursion.excursionTile p s b i =
      tile2 (toward (Tile.Construction.Passes.Fan.StructuralExcursion.excursionPoint (output s b) i)
          (Tile.Construction.Passes.Fan.StructuralExcursion.predecessor (output s b) i))
        (.excursion p s b (Tile.Construction.Passes.Fan.StructuralExcursion.incoming i))
        (toward (Tile.Construction.Passes.Fan.StructuralExcursion.excursionPoint (output s b) i)
          (Tile.Construction.Passes.Fan.StructuralExcursion.successor (output s b) i))
        (.excursion p s b (Tile.Construction.Passes.Fan.StructuralExcursion.outgoing (output s b)
            i)) := rfl
  rw [ht]
  exact tile2_oriented _ _ _ _ (by rw [recv_exc]; exact h.1.symm) (by rw [recv_exc]; exact h.2)

theorem excPiece_oriented (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ Tile.Construction.Passes.Fan.StructuralExcursion.excursionPiece p s b, ∃ d0,
        Oriented x.2 d0 := by
  intro x hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
  exact exc_oriented p s b i

theorem pos_inj {a b c a' b' c' : ℤ} (h : pos a b c = pos a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [pos] using congrFun h 0
  · simpa [pos] using congrFun h 1
  · simpa [pos] using congrFun h 2

open Tile.Construction.Passes.Fan.StructuralStore (storeX sourceStoreY sourceStartY northRunCount rawStorePiece startTile startSecondTile bridgeStartTile northCornerTile northRunTile evenTerminal oddTerminal transitionOf)

/-- The four patches of a changed store cell. -/
theorem changedStore_cases (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (e : Direction 3) :
    (¬ (q = pos (storeX p) (sourceStoreY (output s b).1 - 1) 2 ∧ e = yp) ∧
      ¬ (q = pos (storeX p) (sourceStoreY (output s b).1) 2 ∧ e = ym) ∧
      ¬ (q = pos 2 (sourceStoreY (output s b).1) 0 ∧ e = xp) ∧
      ¬ (q = pos 2 (sourceStoreY (output s b).1) 0 ∧ e = zm) ∧
      changedStoreTile p s b q t e = t e) ∨
    (q = pos (storeX p) (sourceStoreY (output s b).1 - 1) 2 ∧ e = yp ∧
      changedStoreTile p s b q t e = some (.north (.bridge (transition p s b) 0 false))) ∨
    (q = pos (storeX p) (sourceStoreY (output s b).1) 2 ∧ e = ym ∧
      changedStoreTile p s b q t e = some (.north (.bridge (transition p s b) 0 true))) ∨
    (q = pos 2 (sourceStoreY (output s b).1) 0 ∧ changedStoreTile p s b q t e = none) ∨
    (q = pos 2 (sourceStoreY (output s b).1) 0 ∧ e = zm ∧
      changedStoreTile p s b q t e = some (.excursion p s b .entrance)) := by
  unfold changedStoreTile
  split_ifs with c1 c2 c3 c4
  · exact Or.inr (Or.inl ⟨c1.1, c1.2, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨c2.1, c2.2, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c3.1, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c4.1, c4.2, rfl⟩)))
  · exact Or.inl ⟨c1, c2, c3, c4, rfl⟩

/-- The changed store tile at a raw store cell other than the excursion cell. -/
theorem changed_store_oriented (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (d0 : Direction 3) (ht : Oriented t d0)
    (h1 : q = pos (storeX p) (sourceStoreY (output s b).1 - 1) 2 → d0 ≠ yp)
    (h2 : q = pos (storeX p) (sourceStoreY (output s b).1) 2 → d0 = ym)
    (h3 : q ≠ pos 2 (sourceStoreY (output s b).1) 0) :
    Oriented (changedStoreTile p s b q t) d0 := by
  apply patch_oriented ht
  · rcases changedStore_cases p s b q t d0 with ⟨-, -, -, -, h⟩ | ⟨hq, he, -⟩ | ⟨-, he, h⟩ |
      ⟨hq, -⟩ | ⟨hq, -, -⟩
    · rw [h]; exact ht.1
    · exact absurd he (h1 hq)
    · exact ⟨_, h, by rw [he]; rfl⟩
    · exact absurd hq h3
    · exact absurd hq h3
  · intro d g hd hg
    rcases changedStore_cases p s b q t d with ⟨-, -, -, -, h⟩ | ⟨-, he, h⟩ | ⟨hq, he, -⟩ |
      ⟨hq, -⟩ | ⟨hq, -, -⟩
    · exact Or.inl h
    · rw [h] at hg; cases hg; right; rw [he]; rfl
    · exact absurd (he.trans (h2 hq).symm) hd
    · exact absurd hq h3
    · exact absurd hq h3

/-- The changed excursion-entry cell of the store. -/
theorem store_last_oriented (p : Parity) (s : State) (b : Bool) (g₁ gx : Label)
    (hg₁ : recv g₁ = zp) :
    Oriented (changedStoreTile p s b (pos 2 (sourceStoreY (output s b).1) 0)
      (tile2 zp g₁ xp gx)) zp := by
  have hz1 : ¬ pos 2 (sourceStoreY (output s b).1) 0 =
      pos (storeX p) (sourceStoreY (output s b).1 - 1) 2 := fun h => by
    have := (pos_inj h).2.2; omega
  have hz2 : ¬ pos 2 (sourceStoreY (output s b).1) 0 =
      pos (storeX p) (sourceStoreY (output s b).1) 2 := fun h => by
    have := (pos_inj h).2.2; omega
  have hzx : (zp : Direction 3) ≠ xp := by decide
  have hzz : (zp : Direction 3) ≠ zm := by decide
  refine ⟨⟨g₁, ?_, hg₁⟩, ?_⟩
  · simp [changedStoreTile, hz1, hz2, hzx, hzz, tile2]
  · intro d g hd hg
    rcases changedStore_cases p s b (pos 2 (sourceStoreY (output s b).1) 0) (tile2 zp g₁ xp gx) d
      with ⟨-, -, c3, -, h⟩ | ⟨hq, -, -⟩ | ⟨hq, -, -⟩ | ⟨-, h⟩ | ⟨-, he, h⟩
    · rw [h] at hg
      have hx : d ≠ xp := fun hx => c3 ⟨rfl, hx⟩
      simp only [tile2, if_neg hd, if_neg hx] at hg
      cases hg
    · exact absurd hq hz1
    · exact absurd hq hz2
    · rw [h] at hg; cases hg
    · rw [h] at hg; cases hg; rw [he]; rfl

theorem storeY_cases (w : Bool) : sourceStoreY w = 16 ∨ sourceStoreY w = 18 := by
  cases w <;> simp [sourceStoreY]

theorem startY_cases (b : Bool) : sourceStartY b = 3 ∨ sourceStartY b = -1 := by
  cases b <;> simp [sourceStartY]

theorem runCount_eq (b w : Bool) :
    (northRunCount b w : ℤ) = sourceStoreY w - sourceStartY b - 1 := by
  cases b <;> cases w <;> rfl

/-- **Every changed raw store cell is oriented** (except the excursion cell, separately). -/
theorem rawStore_oriented (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ rawStorePiece p s b, ∃ d0, Oriented (changedStoreTile p s b x.1 x.2) d0 := by
  have hy := storeY_cases (output s b).1
  have hys := startY_cases b
  have hc := runCount_eq b (output s b).1
  intro x hx
  cases p
  · simp only [rawStorePiece, Bool.false_eq_true, ↓reduceIte, List.append_nil, evenTerminal,
      List.mem_append,
      List.mem_cons, List.mem_map, List.mem_finRange, true_and, List.not_mem_nil, or_false,
      or_assoc] at hx
    rcases hx with rfl | rfl | rfl | ⟨i, rfl⟩ | rfl | rfl | rfl | rfl | rfl
    · refine ⟨xp, changed_store_oriented _ _ _ _ _ _ (tile2_oriented xp _ zp _ rfl rfl) ?_ ?_ ?_⟩
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).1; omega
    · refine ⟨zm, changed_store_oriented _ _ _ _ _ _ (tile2_oriented zm _ zp _ rfl rfl) ?_ ?_ ?_⟩
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).2.2; omega
    · refine ⟨zm, changed_store_oriented _ _ _ _ _ _ (tile2_oriented zm _ yp _ rfl rfl) ?_ ?_ ?_⟩
      · intro h; have := (pos_inj h).2.1; (try simp only [storeX] at this); omega
      · intro h; have := (pos_inj h).2.1; omega
      · intro h; have := (pos_inj h).2.2; omega
    · refine ⟨ym, changed_store_oriented _ _ _ _ _ _ (tile2_oriented ym _ yp _ rfl rfl) ?_ ?_ ?_⟩
      · intro _; decide
      · intro h; have := (pos_inj h).2.1; have := i.isLt; omega
      · intro h; have := (pos_inj h).2.2; omega
    · refine ⟨ym, changed_store_oriented _ _ _ _ _ _ (tile2_oriented ym _ xp _ rfl rfl) ?_ ?_ ?_⟩
      · intro h; have := (pos_inj h).2.1; omega
      · intro _; rfl
      · intro h; have := (pos_inj h).2.2; omega
    · refine ⟨xm, changed_store_oriented _ _ _ _ _ _ (tile2_oriented xm _ xp _ rfl rfl) ?_ ?_ ?_⟩
      · intro h; have := (pos_inj h).1; (try simp only [storeX] at this); omega
      · intro h; have := (pos_inj h).1; (try simp only [storeX] at this); omega
      · intro h; have := (pos_inj h).2.2; omega
    · refine ⟨xm, changed_store_oriented _ _ _ _ _ _ (tile2_oriented xm _ zm _ rfl rfl) ?_ ?_ ?_⟩
      · intro h; have := (pos_inj h).1; (try simp only [storeX] at this); omega
      · intro h; have := (pos_inj h).1; (try simp only [storeX] at this); omega
      · intro h; have := (pos_inj h).2.2; omega
    · refine ⟨zp, changed_store_oriented _ _ _ _ _ _ (tile2_oriented zp _ zm _ rfl rfl) ?_ ?_ ?_⟩
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).2.2; omega
    · exact ⟨zp, store_last_oriented _ _ _ _ _ rfl⟩
  · simp only [rawStorePiece, if_true, oddTerminal, List.mem_append,
      List.mem_cons, List.mem_map, List.mem_finRange, true_and, List.not_mem_nil, or_false,
      or_assoc] at hx
    rcases hx with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨xp, changed_store_oriented _ _ _ _ _ _ (tile2_oriented xp _ xm _ rfl rfl) ?_ ?_ ?_⟩
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).1; omega
    · refine ⟨xp, changed_store_oriented _ _ _ _ _ _ (tile2_oriented xp _ zp _ rfl rfl) ?_ ?_ ?_⟩
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).1; omega
    · refine ⟨zm, changed_store_oriented _ _ _ _ _ _ (tile2_oriented zm _ zp _ rfl rfl) ?_ ?_ ?_⟩
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).2.2; omega
    · refine ⟨zm, changed_store_oriented _ _ _ _ _ _ (tile2_oriented zm _ yp _ rfl rfl) ?_ ?_ ?_⟩
      · intro h; have := (pos_inj h).2.1; omega
      · intro h; have := (pos_inj h).2.1; omega
      · intro h; have := (pos_inj h).2.2; omega
    · refine ⟨ym, changed_store_oriented _ _ _ _ _ _ (tile2_oriented ym _ yp _ rfl rfl) ?_ ?_ ?_⟩
      · intro _; decide
      · intro h; have := (pos_inj h).2.1; have := i.isLt; omega
      · intro h; have := (pos_inj h).2.2; omega
    · refine ⟨ym, changed_store_oriented _ _ _ _ _ _ (tile2_oriented ym _ zm _ rfl rfl) ?_ ?_ ?_⟩
      · intro h; have := (pos_inj h).2.1; omega
      · intro _; rfl
      · intro h; have := (pos_inj h).2.2; omega
    · refine ⟨zp, changed_store_oriented _ _ _ _ _ _ (tile2_oriented zp _ xp _ rfl rfl) ?_ ?_ ?_⟩
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).2.2; omega
    · refine ⟨xm, changed_store_oriented _ _ _ _ _ _ (tile2_oriented xm _ xp _ rfl rfl) ?_ ?_ ?_⟩
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).2.2; omega
    · refine ⟨xm, changed_store_oriented _ _ _ _ _ _ (tile2_oriented xm _ xp _ rfl rfl) ?_ ?_ ?_⟩
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).2.2; omega
    · refine ⟨xm, changed_store_oriented _ _ _ _ _ _ (tile2_oriented xm _ zm _ rfl rfl) ?_ ?_ ?_⟩
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).2.2; omega
    · exact ⟨zp, store_last_oriented _ _ _ _ _ rfl⟩

theorem nativeStore_oriented (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeStorePiece p s b, ∃ d0, Oriented x.2 d0 := by
  intro x hx
  simp only [nativeStorePiece, List.mem_flatMap] at hx
  obtain ⟨y, hy, hx⟩ := hx
  have hc := rawStore_oriented p s b y hy
  split_ifs at hx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨ym, tile2_oriented ym _ yp _ rfl rfl⟩
    · exact hc
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact hc

open Tile.Construction.Passes.Fan.StructuralReturn (returnPoints returnPoint returnTile)

theorem retB_true : ∀ p w, retB p w = true := by decide +kernel

/-- The four patches of a changed return cell. -/
theorem changedReturn_cases (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) (e : Direction 3) :
    (¬ (i.val = 0 ∧ e = xm) ∧ ¬ (i.val = 0 ∧ e = zm) ∧
      ¬ (crossesDown p (output s b).1 i = true ∧ e = ym) ∧
      ¬ (crossesIn p (output s b).1 i = true ∧ e = yp) ∧
      changedReturnTile p s b i e = returnTile p s b i e) ∨
    (i.val = 0 ∧ e = xm ∧ changedReturnTile p s b i e = none) ∨
    (i.val = 0 ∧ e = zm ∧ changedReturnTile p s b i e = some (.excursion p s b .exit)) ∨
    (crossesDown p (output s b).1 i = true ∧ e = ym ∧
      changedReturnTile p s b i e = some (.north (.bridge (transition p s b) 1 false))) ∨
    (crossesIn p (output s b).1 i = true ∧ e = yp ∧
      changedReturnTile p s b i e = some (.north (.bridge (transition p s b) 1 true))) := by
  unfold changedReturnTile
  split_ifs with c1 c2 c3 c4
  · exact Or.inr (Or.inl ⟨c1.1, c1.2, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨c2.1, c2.2, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c3.1, c3.2, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c4.1, c4.2, rfl⟩)))
  · exact Or.inl ⟨c1, c2, c3, c4, rfl⟩

theorem return_oriented (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    ∃ d0, Oriented (changedReturnTile p s b i) d0 := by
  have h := List.all_eq_true.mp (retB_true p (output s b).1) i (List.mem_finRange i)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hA, hA0⟩, hB⟩, hD⟩, hI⟩ := h
  have hout : ∀ d g, d ≠ toward (returnPoint p (output s b).1 i)
      (Tile.Construction.Passes.Fan.StructuralReturn.predecessor p (output s b).1 i) →
          returnTile p s b i d = some g →
      d = (recv g).opposite := by
    intro d g hd hg
    simp only [returnTile, if_neg hd] at hg
    split_ifs at hg with hd2
    all_goals first
      | (cases hg; done)
      | (cases hg; rw [hd2, hB]; congr 1; split_ifs <;> first | rfl | (exfalso; simp_all))
  by_cases h0 : i.val = 0
  · refine ⟨zm, ⟨.excursion p s b .exit, ?_, rfl⟩, ?_⟩
    · rcases changedReturn_cases p s b i zm with ⟨-, c2, -, -, -⟩ | ⟨-, he, -⟩ | ⟨-, -, h⟩ |
        ⟨-, he, -⟩ | ⟨-, he, -⟩
      · exact absurd ⟨h0, rfl⟩ c2
      · exact absurd he (by decide)
      · exact h
      · exact absurd he (by decide)
      · exact absurd he (by decide)
    · intro d g hd hg
      rcases changedReturn_cases p s b i d with ⟨c1, -, -, -, h⟩ | ⟨-, -, h⟩ | ⟨-, he, -⟩ |
        ⟨-, he, h⟩ | ⟨hc, -, -⟩
      · rw [h] at hg
        exact hout d g (by rw [hA0 h0]; exact fun hx => c1 ⟨h0, hx⟩) hg
      · rw [h] at hg; cases hg
      · exact absurd he hd
      · rw [h] at hg; cases hg; rw [he]; rfl
      · exact absurd h0 (hI hc).1
  · refine ⟨toward (returnPoint p (output s b).1 i)
      (Tile.Construction.Passes.Fan.StructuralReturn.predecessor p (output s b).1 i), ?_⟩
    have hbase : Oriented (returnTile p s b i) (toward (returnPoint p (output s b).1 i)
        (Tile.Construction.Passes.Fan.StructuralReturn.predecessor p (output s b).1 i)) :=
      ⟨⟨.north (.returnPath (transition p s b) i.val), by simp [returnTile], by
        exact (hA h0).symm⟩, hout⟩
    apply patch_oriented hbase
    · rcases changedReturn_cases p s b i (toward (returnPoint p (output s b).1 i)
          (Tile.Construction.Passes.Fan.StructuralReturn.predecessor p (output s b).1 i)) with
        ⟨-, -, -, -, h⟩ | ⟨hz, -, -⟩ | ⟨hz, -, -⟩ | ⟨hc, he, -⟩ | ⟨-, he, h⟩
      · rw [h]; exact hbase.1
      · exact absurd hz h0
      · exact absurd hz h0
      · exact absurd he (hD hc)
      · exact ⟨_, h, by rw [he]; rfl⟩
    · intro d g hd hg
      rcases changedReturn_cases p s b i d with ⟨-, -, -, -, h⟩ | ⟨hz, -, -⟩ | ⟨hz, -, -⟩ |
        ⟨-, he, h⟩ | ⟨hc, he, -⟩
      · exact Or.inl h
      · exact absurd hz h0
      · exact absurd hz h0
      · rw [h] at hg; cases hg; right; rw [he]; rfl
      · exact absurd (he.trans (hI hc).2.symm) hd

theorem nativeReturnPath_oriented (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPath p s b, ∃ d0, Oriented x.2 d0 := by
  intro x hx
  simp only [nativeReturnPath, List.mem_flatMap] at hx
  obtain ⟨i, -, hx⟩ := hx
  split_ifs at hx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact return_oriented p s b i
    · exact ⟨yp, tile2_oriented yp _ ym _ rfl rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact return_oriented p s b i

theorem lo_changed_oriented (p : Parity) (s : State) (b : Bool) (g : Label) (hg : recv g = xm)
    (gz : Label) :
    Oriented (changedLoTile p s b (pos 7 1 0) (tile2 xm g zp gz)) xm := by
  have hc : changedLoTile p s b (pos 7 1 0) (tile2 xm g zp gz) =
      tile2 xm g xp (.guide p (nextState s b) .entrance) := by
    funext e
    unfold changedLoTile tile2
    have d1 : (zp : Direction 3) ≠ xm := by decide
    have d2 : (zp : Direction 3) ≠ xp := by decide
    have d3 : (xp : Direction 3) ≠ xm := by decide
    have d4 : (xp : Direction 3) ≠ zp := by decide
    by_cases h1 : e = zp
    · subst h1; simp [d1, d2]
    · by_cases h2 : e = xp
      · subst h2; simp [d3, d4]
      · simp [h1, h2]
  rw [hc]
  exact tile2_oriented _ _ _ _ hg rfl

theorem nativeReturnPiece_oriented (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPiece p s b, ∃ d0, Oriented x.2 d0 := by
  intro x hx
  simp only [nativeReturnPiece, List.mem_append] at hx
  rcases hx with hx | hx
  · exact nativeReturnPath_oriented p s b x hx
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    cases p
    · simp only
        [Bool.false_eq_true, ↓reduceIte, Tile.Construction.Passes.Fan.StructuralReturn.evenLoTail,
        List.mem_cons, List.not_mem_nil,
        or_false] at hy
      rcases hy with rfl | rfl | rfl
      · have he : changedLoTile false s b (pos 5 1 0)
            (tile2 xm (.north (.lo false (nextState s b) 0)) xp
              (.north (.lo false (nextState s b) 1))) =
            tile2 xm (.north (.lo false (nextState s b) 0)) xp
              (.north (.lo false (nextState s b) 1)) := by
          funext e
          simp [changedLoTile, show pos 5 1 0 ≠ pos 7 1 0 by decide]
        exact ⟨xm, by rw [he]; exact tile2_oriented _ _ _ _ rfl rfl⟩
      · have he : changedLoTile false s b (pos 6 1 0)
            (tile2 xm (.north (.lo false (nextState s b) 1)) xp
              (.north (.lo false (nextState s b) 2))) =
            tile2 xm (.north (.lo false (nextState s b) 1)) xp
              (.north (.lo false (nextState s b) 2)) := by
          funext e
          simp [changedLoTile, show pos 6 1 0 ≠ pos 7 1 0 by decide]
        exact ⟨xm, by rw [he]; exact tile2_oriented _ _ _ _ rfl rfl⟩
      · exact ⟨xm, lo_changed_oriented _ _ _ _ rfl _⟩
    · simp only [↓reduceIte, Tile.Construction.Passes.Fan.StructuralReturn.oddLoTail, List.mem_cons,
        List.not_mem_nil,
        or_false] at hy
      subst hy
      exact ⟨xm, lo_changed_oriented _ _ _ _ rfl _⟩

theorem fork_oriented (p : Parity) (s : State) (b : Bool) :
    Oriented (forkTile p s b) xm := by
  have : forkTile p s b = tile3 xm (.guide p (nextState s b) .fork) zp
      (.north (.lo p (nextState s b) 3)) yp (.resetStart p (resetKey (nextState s b))) := rfl
  rw [this]
  exact tile3_oriented _ _ _ _ _ _ rfl rfl rfl

/-- **Every station row is oriented.** -/
theorem stationPiece_oriented (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ stationPiece p s b, ∃ d0, Oriented x.2 d0 := by
  intro x hx
  simp only [stationPiece, nativeStationPiece, List.mem_append, List.mem_singleton,
    or_assoc] at hx
  rcases hx with h | h | h | h | h | rfl
  · exact readerPiece_oriented p s b x h
  · exact nativeStore_oriented p s b x h
  · exact excPiece_oriented p s b x h
  · exact nativeReturnPiece_oriented p s b x h
  · exact guidePiece_oriented p _ x h
  · exact ⟨xm, fork_oriented p s b⟩

end Station

/-- **Every tile of the FAN-owned source family is oriented.** -/
theorem own_oriented (t : PhysicalTile 3 Label) (ht : t ∈
    Tile.Construction.Passes.Fan.String.ownFamily.stock) :
    ∃ d0, Oriented t d0 := by
  rw [Tile.Construction.Passes.Fan.String.ownFamily, Tile.Construction.Family.Family.stock_union,
      Finset.mem_union] at ht
  rcases ht with ht | ht
  · obtain ⟨p, s, b, q, hq⟩ := (Tile.Construction.Passes.Fan.Station.mem_stationFamily_stock_iff
      t).mp ht
    exact stationPiece_oriented p s b _ hq
  · obtain ⟨⟨p, r⟩, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    exact role_oriented p r

theorem input_spec (t : PhysicalTile 3 Label) (ht : t ∈
    Tile.Construction.Passes.Fan.String.ownFamily.stock) :
    Oriented t (input t) := by
  classical
  have h := own_oriented t ht
  unfold input
  rw [dif_pos h]
  exact Classical.choose_spec h

end Tile.Construction.Passes.Fan.Orientation



end

-- source: Tile.Construction.Select.StoreSpellingClass
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.Construction.Family.SelectSpelling Tile.Construction.Prefix.Q6ECodebook

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

open Tile.Construction.Select.Select (Label)

theorem NoByteBA.append {b : UInt8} {A B : ByteArray} (hA : NoByteBA b A) (hB : NoByteBA b B) :
    NoByteBA b (A ++ B) := by
  intro i hi
  by_cases h : i < A.size
  · rw [ByteArray.getElem_append_left h]
    exact hA i h
  · rw [ByteArray.getElem_append_right (by omega)]
    exact hB _ (by rw [ByteArray.size_append] at hi; omega)

/-- A byte absent from the ten decimal digits is absent from every decimal numeral
(`Tile.Construction.Select.SkipRows.noByte_toString`). -/
theorem noByte_toString (b : UInt8)
    (hb : ∀ k < 10, NoByteBA b [Nat.digitChar k].utf8Encode) (n : ℕ) :
    NoByte b (toString n) := by
  change NoByteBA b (toString n).toByteArray
  rw [Nat.toString_eq_ofList_toDigits, String.toByteArray_ofList]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [Nat.toDigits_eq_if (by omega)]
    split
    · exact hb n ‹_›
    · rw [List.utf8Encode_append]
      exact NoByteBA.append (ih _ (by omega)) (hb _ (Nat.mod_lt _ (by omega)))

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Passes.Fan.SpellWord
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.SpellWord

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

open Tile.Construction.Select.StoreSpelling (NoStartIn NoByte NoByte.append noStartIn_of_noByte noByte_toString)

open Tile.Construction.Labels.ReplaceChunks (concat render Chunk replace_chunks concat_cons concat_nil)

theorem ne_of_noStartIn {s pat : String} (hp : 0 < pat.toByteArray.size)
    (h : NoStartIn s pat) : s ≠ pat := by
  rintro rfl
  obtain ⟨k, hk, -, hne⟩ := h 0 hp
  exact hne (by simp)

/-- **Replacing the `FAN` token.** -/
theorem replace_fan (F B F' : String) (w : List Piece) (hw : GoodW w)
    (hF0 : 0 < F.toByteArray.size) (hFb : F.toByteArray[0]'hF0 = 70)
    (hB : 0 < B.utf8ByteSize ∧ NoStartIn B F) :
    (renderW F B w).replace F F' = renderW F' B w := by
  have hFne : F ≠ "" := by
    rintro rfl; simp at hF0
  have hlit : ∀ s, NoByte 70 s → NoStartIn s F := fun s hs =>
    noStartIn_of_noByte hF0 (hFb ▸ hs)
  rw [renderW, replace_chunks F F' hFne]
  · unfold render renderW
    congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro x hx
    cases x with
    | fan => simp [pieceStr]
    | bf => simp [pieceStr, ne_of_noStartIn hF0 hB.2]
    | lit s =>
        have := (hw _ hx)
        simp only [GoodP] at this
        simp [pieceStr, ne_of_noStartIn hF0 (hlit s this.2.1)]
  · intro c hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
    cases x with
    | fan => exact Or.inl rfl
    | bf => exact Or.inr hB
    | lit s =>
        have := (hw _ hx)
        simp only [GoodP] at this
        exact Or.inr ⟨this.1, hlit s this.2.1⟩

/-- **Replacing the `BF` token.** -/
theorem replace_bf (F B B' : String) (w : List Piece) (hw : GoodW w)
    (hB0 : 0 < B.toByteArray.size) (hBb : B.toByteArray[0]'hB0 = 66)
    (hF : 0 < F.utf8ByteSize ∧ NoStartIn F B) :
    (renderW F B w).replace B B' = renderW F B' w := by
  have hBne : B ≠ "" := by
    rintro rfl; simp at hB0
  have hlit : ∀ s, NoByte 66 s → NoStartIn s B := fun s hs =>
    noStartIn_of_noByte hB0 (hBb ▸ hs)
  rw [renderW, replace_chunks B B' hBne]
  · unfold render renderW
    congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro x hx
    cases x with
    | fan => simp [pieceStr, ne_of_noStartIn hB0 hF.2]
    | bf => simp [pieceStr]
    | lit s =>
        have := (hw _ hx)
        simp only [GoodP] at this
        simp [pieceStr, ne_of_noStartIn hB0 (hlit s this.2.2)]
  · intro c hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
    cases x with
    | fan => exact Or.inr hF
    | bf => exact Or.inl rfl
    | lit s =>
        have := (hw _ hx)
        simp only [GoodP] at this
        exact Or.inr ⟨this.1, hlit s this.2.2⟩

theorem fanTok_chunk : ∀ side : Fin 4, 0 < (fanTok side).utf8ByteSize ∧
    NoStartIn (fanTok side) "BF0" ∧ NoStartIn (fanTok side) (bfTok side) := by decide

theorem bf0_chunk : 0 < "BF0".utf8ByteSize ∧ NoStartIn "BF0" "FAN0" := by decide

/-- **The side spelling of a word replaces exactly its tokens.** -/
theorem sideSpell_word (side : Fin 4) (w : List Piece) (hw : GoodW w) :
    Tile.Construction.Passes.Fan.String.sideSpell side (renderW "FAN0" "BF0" w) =
        renderW (fanTok side) (bfTok side) w := by
  unfold Tile.Construction.Passes.Fan.String.sideSpell
  rw [replace_fan "FAN0" "BF0" ("FAN" ++ toString side.val) w hw (by decide) (by decide)
      bf0_chunk]
  exact replace_bf _ "BF0" ("BF" ++ toString side.val) w hw (by decide) (by decide)
    ⟨(fanTok_chunk side).1, (fanTok_chunk side).2.1⟩

theorem ssn (p : Parity) (s : State) :
    stateSourceName p s = paritySpell p ++ (":k" ++ stateName s) := by
  rw [stateSourceName, String.append_assoc]; rfl

/-- **Every FAN spelling is the rendering of its word.** -/
theorem spell_eq_word (g : Label) : spell g = renderW "FAN0" "BF0" (word g) := by
  rcases g with ⟨g⟩ | ⟨p, s, g⟩ | ⟨p, s, b, g⟩ | ⟨p, k⟩ | ⟨p, g⟩ | ⟨p, g⟩ | ⟨p, k⟩ | p | p <;>
  (try cases g) <;> (try cases k) <;>
  (dsimp only [spell, northPortSpell, northBase, sourceTuple, guidePortSpell,
    excursionPortSpell, resetKeySpell, westPortSpell, routePortSpell, gateWireSpell, word,
    northWord, baseW, tupW, oneW, routeW, renderW, pieceStr, List.map]) <;>
  apply String.toList_injective <;>
  simp only [ssn, stateName, SR, concat_cons, concat_nil, String.toList_append,
    String.reduceToList, List.cons_append, List.nil_append, List.append_assoc,
    List.append_nil]

theorem NB.app {a b : String} (ha : NB a) (hb : NB b) : NB (a ++ b) :=
  ⟨NoByte.append ha.1 hb.1, NoByte.append ha.2 hb.2⟩

theorem NB_par (p : Parity) : NB (paritySpell p) := by
  cases p <;> exact ⟨by decide, by decide⟩

theorem NB_bit (b : Bool) : NB (bitSpell b) := by
  cases b <;> exact ⟨by decide, by decide⟩

theorem NB_nat (n : Nat) : NB (toString n) :=
  ⟨noByte_toString 70 (by decide) n, noByte_toString 66 (by decide) n⟩

theorem NB_ite (c : Prop) [Decidable c] {a b : String} (ha : NB a) (hb : NB b) :
    NB (if c then a else b) := by
  split <;> assumption

theorem NB_SR (s : State) : NB (SR s) := NB_nat _

theorem NB_edge (e : StoreEdge) : NB (storeEdgeSpell e) := by
  cases e <;> exact ⟨by decide, by decide⟩

theorem pos_left {a b : String} (h : 0 < a.utf8ByteSize) : 0 < (a ++ b).utf8ByteSize := by
  simp only [String.utf8ByteSize_append]; omega

theorem good_lit {s : String} (h0 : 0 < s.utf8ByteSize) (h : NB s) : GoodP (.lit s) :=
  ⟨h0, h.1, h.2⟩

theorem good_cons_lit {s : String} {w : List Piece} (h0 : 0 < s.utf8ByteSize) (h : NB s)
    (hw : GoodW w) : GoodW (.lit s :: w) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact good_lit h0 h
  · exact hw x hx

theorem good_cons_fan {w : List Piece} (hw : GoodW w) : GoodW (.fan :: w) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · trivial
  · exact hw y hy

theorem good_cons_bf {w : List Piece} (hw : GoodW w) : GoodW (.bf :: w) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · trivial
  · exact hw y hy

theorem good_nil : GoodW [] := fun _ h => absurd h List.not_mem_nil

/-- **No literal piece of a FAN word has an `F` or a `B` byte.** -/
theorem word_good (g : Label) : GoodW (word g) := by
  rcases g with ⟨g⟩ | ⟨p, s, g⟩ | ⟨p, s, b, g⟩ | ⟨p, k⟩ | ⟨p, g⟩ | ⟨p, g⟩ | ⟨p, k⟩ | p | p <;>
  (try cases g) <;> (try cases k) <;>
  simp only [word, northWord, baseW, tupW, oneW, routeW] <;> ((
                                                                 repeat (first
                                                                     | exact good_nil
                                                                     | refine good_cons_fan ?_
                                                                     | refine good_cons_bf ?_
                                                                     | (refine good_cons_lit ?_ ?_ ?_ <;> [(open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellWord Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Select.StoreSpelling Tile.Construction.Labels.ReplaceChunks in (repeat (first | decide +kernel | apply pos_left))); (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellWord Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Select.StoreSpelling Tile.Construction.Labels.ReplaceChunks in (
                                                                               repeat (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellWord Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Select.StoreSpelling Tile.Construction.Labels.ReplaceChunks in (
                                                                                   first
                                                                                       | with_reducible apply Tile.Construction.Passes.Fan.SpellWord.NB.app
                                                                                       | with_reducible exact Tile.Construction.Passes.Fan.SpellWord.NB_par _
                                                                                       | with_reducible exact Tile.Construction.Passes.Fan.SpellWord.NB_bit _
                                                                                       | with_reducible exact Tile.Construction.Passes.Fan.SpellWord.NB_nat _
                                                                                       | with_reducible exact Tile.Construction.Passes.Fan.SpellWord.NB_SR _
                                                                                       | with_reducible exact Tile.Construction.Passes.Fan.SpellWord.NB_edge _
                                                                                       | with_reducible apply @Tile.Construction.Passes.Fan.SpellWord.NB_ite
                                                                                       | decide +kernel)))); skip]))))

/-- **The side spelling of a FAN label is the side rendering of its word.** -/
theorem labelName_eq_word (side : Fin 4) (g : Label) :
    Tile.Construction.Passes.Fan.String.labelName side g =
        renderW (fanTok side) (bfTok side) (word g) := by
  unfold Tile.Construction.Passes.Fan.String.labelName
  rw [spell_eq_word]
  exact sideSpell_word side _ (word_good g)

end Tile.Construction.Passes.Fan.SpellWord



end

-- source: Tile.Construction.Seed.RootedNative
section

set_option autoImplicit false

namespace Tile.Construction.Seed.RootedNative

open Tile.ATAM Tile.Geometry Tile.Simulation

section Presenter

variable {SL : Type} [DecidableEq SL]

end Presenter

section Exposure

open Tile.Checker.FiniteSeed

open Tile.Construction.Seed.Columns (Entry dirOf dirIndex decodePort seedManifest cellPos colCell colTemplate gateCell)

open Tile.Construction.Seed.MacroSeedGlue (moveCell movedM move mapTile)

open Tile.Construction.Seed.MacroSeedCensus (pos lanePath laneX laneY trunk)

open Tile.Construction.Seed.MacroSeedLane (resOrigin)

open Tile.Construction.Seed.MacroSeedProgram (centreRel)

open Tile.Construction.Seed.MacroSeedBranch (branchTemplates headFix tdnTemplates headEntry)

open Tile.Construction.Seed.MacroSeedValid

end Exposure

section NativePorts

open Tile.Construction.Seed.MacroSeedValid

section SeedEq

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory

end SeedEq

/-- The port label has the north namespace byte `n` at index 7. -/
theorem port_char (k : Fin 4) :
    (Tile.Construction.Seed.Inventory.runtimeLabel (Tile.Construction.Seed.ColumnsTdn.portCode,
        k)).toList[7]? = some 'n' := by
  have hname : Tile.Construction.Seed.Inventory.labelName
      Tile.Construction.Seed.ColumnsTdn.portCode =
      Tile.Construction.Labels.DRPString.portLabel := by
    simp only [Tile.Construction.Seed.Inventory.labelName,
        Tile.Construction.Seed.ColumnsTdn.portCode_name, Option.getD_some]
    rfl
  unfold Tile.Construction.Seed.Inventory.runtimeLabel
  rw [hname]
  fin_cases k <;> decide

/-- No frame suffix contains the byte `n`. -/
theorem suffix_no_n : ∀ j : Fin 4, 'n' ∉ (Tile.Construction.Frames.Frozen.suffix j).toList := by
    decide

/-- A frame suffix does not create the namespace byte. -/
theorem char7_of_label (j : Fin 4) (a : String)
    (h : (Tile.Construction.Frames.Frozen.label j a).toList[7]? = some 'n') : a.toList[7]? =
        some 'n' := by
  unfold Tile.Construction.Frames.Frozen.label at h
  rw [String.toList_append] at h
  by_cases hl : 7 < a.toList.length
  · rwa [List.getElem?_append_left hl] at h
  · rw [List.getElem?_append_right (by omega)] at h
    exact absurd (List.mem_of_getElem? h) (suffix_no_n j)

end NativePorts

section ItemTwo

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

section Census

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

end Census

end ItemTwo

end Tile.Construction.Seed.RootedNative



end

-- source: Tile.Construction.Orientation.RaceRet
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.RaceRet

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Race.Race55Source (Role nativeTile aIn sIn)

open Tile.Construction.Return.Generated (inventoryTileAt)

open Tile.Construction.Return.RetNativeJ (rotD fN)

open Tile.Construction.Race.Labels (raceTile theta)

open Tile.Construction.Return.RetContact (predOf)

open Tile.Construction.Return.RetLabels (stripped tag)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock nonblank)

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairStock.E
    Tile.Construction.Passes.Delay.DepositRepairStock.N starInventory

attribute [local irreducible] Tile.Construction.Return.RetContact.retCheck

/-- A label with an admissible byte `7` keeps it under a suffix and a frame. -/
theorem not_port_of_byte7 (j : Fin 4) (a t : String) (ha : byte7OK a = true) :
    ¬ Tile.Construction.Seed.RootedNative.portP (Tile.Construction.Frames.Frozen.label j
        (a ++ t)) := by
  rintro ⟨k, hk⟩
  have h := Tile.Construction.Seed.RootedNative.port_char k
  rw [← hk] at h
  have h7 := Tile.Construction.Seed.RootedNative.char7_of_label j _ h
  unfold byte7OK at ha
  cases hx : a.toList[7]? with
  | none => rw [hx] at ha; cases ha
  | some c =>
    rw [hx] at ha
    have hlt : 7 < a.toList.length := by
      by_contra hn
      rw [List.getElem?_eq_none (by omega)] at hx
      cases hx
    rw [String.toList_append, List.getElem?_append_left hlt, hx] at h7
    cases h7
    exact absurd ha (by decide)

end Tile.Construction.Orientation.RaceRet



end

-- source: Tile.Construction.Orientation.Fan
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Fan

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Labels.Inventory

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Family.OwnedCore (HeadIn)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock nonblank)

open Tile.Construction.Family.OwnedFrame (turnJ tile_face)

open Tile.Construction.Passes.Fan.SpellWord (fanTok bfTok)

open Tile.Construction.Passes.Fan.SpellInj (Apart)

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairStock.E
    Tile.Construction.Passes.Delay.DepositRepairStock.N starInventory

theorem fanTile_face (s : Fin 4) (t : PhysicalTile 3 Label) (d : Direction 3) :
    fanTile s t (turnJ (Tile.Construction.Passes.Fan.String.outerFrame s) d) =
      (t d).map fun g => Tile.Construction.Frames.Frozen.label
          (Tile.Construction.Passes.Fan.String.outerFrame s)
          (Tile.Construction.Passes.Fan.String.labelName s g) := by
  unfold fanTile
  rw [tile_face]
  change ((t d).map (Tile.Construction.Passes.Fan.String.labelName s)).map _ = _
  rw [Option.map_map]
  rfl

theorem labelName_fanHead (s : Fin 4) (g : Label) (hg : isBF g = false) :
    ∃ r, Tile.Construction.Passes.Fan.String.labelName s g = "c43-r1-" ++ (fanTok s ++ r) := by
  rw [Tile.Construction.Passes.Fan.SpellWord.labelName_eq_word]
  (open Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.Spelling Tile.Construction.Labels.ReplaceChunks in (
      
          rcases g with
            ⟨(⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _, _⟩)⟩ |
            ⟨_, _, (_ | _ | _)⟩ | ⟨_, _, _, (_ | _ | _)⟩ | ⟨_, (_ | _)⟩ | ⟨_, (_ | _ | _)⟩ |
            ⟨_, (_ | _ | _ | _ | ⟨_, _⟩ | _)⟩ | ⟨_, _⟩ | _ | _)) <;> simp only [isBF, Bool.true_eq_false] at hg <;>
    simp only [Tile.Construction.Passes.Fan.SpellWord.word,
        Tile.Construction.Passes.Fan.SpellWord.northWord,
        Tile.Construction.Passes.Fan.SpellWord.baseW,
      Tile.Construction.Passes.Fan.SpellWord.tupW, Tile.Construction.Passes.Fan.SpellWord.oneW,
          Tile.Construction.Passes.Fan.SpellWord.routeW,
      Tile.Construction.Passes.Fan.SpellWord.renderW, List.map_cons,
          Tile.Construction.Passes.Fan.SpellWord.pieceStr,
      Tile.Construction.Labels.ReplaceChunks.concat_cons] <;> exact ⟨_, rfl⟩

theorem labelName_bfHead (s : Fin 4) (g : Label) (hg : isBF g = true) :
    ∃ r, Tile.Construction.Passes.Fan.String.labelName s g = "c43-r1-" ++ (bfTok s ++ r) := by
  rw [Tile.Construction.Passes.Fan.SpellWord.labelName_eq_word]
  (open Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.Spelling Tile.Construction.Labels.ReplaceChunks in (
      
          rcases g with
            ⟨(⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _, _⟩)⟩ |
            ⟨_, _, (_ | _ | _)⟩ | ⟨_, _, _, (_ | _ | _)⟩ | ⟨_, (_ | _)⟩ | ⟨_, (_ | _ | _)⟩ |
            ⟨_, (_ | _ | _ | _ | ⟨_, _⟩ | _)⟩ | ⟨_, _⟩ | _ | _)) <;> simp only [isBF, Bool.false_eq_true] at hg <;>
    simp only [Tile.Construction.Passes.Fan.SpellWord.word,
        Tile.Construction.Passes.Fan.SpellWord.renderW, List.map_cons,
      Tile.Construction.Passes.Fan.SpellWord.pieceStr,
          Tile.Construction.Labels.ReplaceChunks.concat_cons] <;> exact ⟨_, rfl⟩

theorem head_or (s : Fin 4) (g : Label) :
    ∃ T r, Tile.Construction.Passes.Fan.String.labelName s g = "c43-r1-" ++ (T ++ r) ∧
      ((isBF g = false ∧ T = fanTok s) ∨ (isBF g = true ∧ T = bfTok s)) := by
  cases hb : isBF g
  · obtain ⟨r, hr⟩ := labelName_fanHead s g hb
    exact ⟨_, r, hr, Or.inl ⟨rfl, rfl⟩⟩
  · obtain ⟨r, hr⟩ := labelName_bfHead s g hb
    exact ⟨_, r, hr, Or.inr ⟨rfl, rfl⟩⟩

theorem input_label (s : Fin 4) (t : PhysicalTile 3 Label)
    (ht : t ∈ Tile.Construction.Passes.Fan.String.ownFamily.stock) :
    ∃ g, t (Tile.Construction.Passes.Fan.Orientation.input t) = some g :=
  let ⟨g, hg, _⟩ := (Tile.Construction.Passes.Fan.Orientation.input_spec t ht).1
  ⟨g, hg⟩

theorem hin : ∀ s : Src, (tileRaw s (input s)).isSome = true := by
  intro s
  cases s with
  | fan s t ht hmem =>
    obtain ⟨g, hg⟩ := input_label s t ht
    show (fanTile s t (turnJ (Tile.Construction.Passes.Fan.String.outerFrame s)
      (Tile.Construction.Passes.Fan.Orientation.input t))).isSome = true
    simp only [fanTile_face, hg, Option.map_some, Option.isSome_some]

theorem byte7_fan : ∀ s : Fin 4, Tile.Construction.Orientation.RaceRet.byte7OK
    ("c43-r1-" ++ fanTok s) = true := by
  decide +kernel

theorem byte7_bf : ∀ s : Fin 4, Tile.Construction.Orientation.RaceRet.byte7OK
    ("c43-r1-" ++ bfTok s) = true := by
  decide +kernel

/-- No framed FAN label is a port label. -/
theorem not_port (s : Fin 4) (g : Label) :
    ¬ Tile.Construction.Seed.RootedNative.portP
      (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Fan.String.outerFrame s)
          (Tile.Construction.Passes.Fan.String.labelName s g)) := by
  obtain ⟨T, r, hr, hT⟩ := head_or s g
  rw [hr, ← String.append_assoc]
  apply Tile.Construction.Orientation.RaceRet.not_port_of_byte7
  rcases hT with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact byte7_fan s
  · exact byte7_bf s

theorem hinOK_proof : ∀ s : Src, ¬ Tile.Construction.Orientation.Cone.PortFace (tileRaw s) (input s) := by
  intro s
  cases s with
  | fan s t ht hmem =>
    rintro ⟨hz, l, hl, hport⟩
    rw [← hz] at hl
    obtain ⟨g, hg⟩ := input_label s t ht
    change fanTile s t (turnJ (Tile.Construction.Passes.Fan.String.outerFrame s)
      (Tile.Construction.Passes.Fan.Orientation.input t)) = some l at hl
    simp only [fanTile_face, hg, Option.map_some, Option.some.injEq] at hl
    rw [← hl] at hport
    exact not_port s g hport

end Tile.Construction.Orientation.Fan



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Orientation in
open Tile.Construction.Orientation.Fan in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Labels.Inventory in
open Tile.Construction.Passes.Fan.Core in
open Tile.Construction.Family.OwnedCore (HeadIn) in
open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory) in
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock nonblank) in
open Tile.Construction.Family.OwnedFrame (turnJ) in
open Tile.Construction.Passes.Fan.SpellWord (fanTok bfTok) in
open Tile.Construction.Passes.Fan.SpellInj (Apart) in
theorem solution :
    ∀ s : Src, ¬ Tile.Construction.Orientation.Cone.PortFace (tileRaw s) (input s) :=
  @Tile.Construction.Orientation.Fan.hinOK_proof
end
