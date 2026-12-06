-- Prove2me | solution 1 for Tile.Construction.Dispatch.ReturnRegistration.raw_dispatch_return_admitted
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-28T03:01:09.550274+00:00
-- url     : https://prove2.me/submissions/06fc84fd-16ff-46ed-9177-3ff0da5b56cb

import Definitions.hex_ea.hex_4c.Def_Tile_Construction_Tower_PredCell
import Definitions.hex_18.hex_61.Def_Tile_Construction_Dispatch_GuideOccupied
import Definitions.hex_15.hex_6b.Def_Tile_Construction_Select_SeamLifts
import Definitions.hex_f5.hex_eb.Def_Tile_Construction_Passes_Cbp_Level
import Definitions.hex_c1.hex_f8.Def_Tile_Construction_Tower_BlockedOccupied
import Theorems.hex_7b.hex_71.Thm_Tile_Construction_Passes_Cbp_StationLinks_odd_wf
import Theorems.hex_24.hex_64.Thm_Tile_Construction_Return_KeyedReturnLinks_body_chain
import Theorems.hex_b4.hex_f4.Thm_Tile_Construction_Return_KeyedFibre_star_fibre
import Theorems.hex_86.hex_0e.Thm_Tile_Construction_Return_KeyedReturnContact_body_contact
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
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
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
import Mathlib.Data.List.Basic
import Mathlib.Tactic
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Mathlib.Computability.Primrec.List
import Init.Data.Nat.Lemmas
import Init.Data.List.Lemmas
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Aesop.Search.Queue
import Init.Classical
import Init.Control.Id
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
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
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.List.Zip
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Option.Basic
import Init.Data.Ord.Basic
import Init.Data.Zero
import Init.Ext
import Init.GetElem
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.PropLemmas
import Init.SizeOf
import Init.WF
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.SProd
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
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
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Result
import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Size
import Std.Data.String.ToNat
import Init.Data.BitVec.Basic
import Init.Data.List.BasicAux
import Init.Data.List.Sublist
import Init.Data.String.Lemmas.StringOrder
import Init.Data.Sum.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Util
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.List.Monad
import Mathlib.Data.Multiset.Range
import Mathlib.Order.PiLex
import Mathlib.Order.WithBot
import Batteries.Data.Fin.Lemmas
import Init.Control.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.Sort.Basic
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Log2
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.Rat.Basic
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Data.Vector.Basic
import Init.Tactics
import Init.WFExtrinsicFix
import Lean
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Order.CauSeq.Basic
import Mathlib.Algebra.Order.CauSeq.Completion
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Algebra.Ring.Rat
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Int
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Computability.Partrec
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Option.NAry
import Mathlib.Data.PNat.Notation
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rel
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.Operations
import Mathlib.Logic.Basic
import Mathlib.Logic.ExistsUnique
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.Disjoint
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Fin.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Lex
import Mathlib.Order.Notation
import Mathlib.Order.OrderDual
import Mathlib.Order.RelClasses
import Mathlib.Order.SetNotation
import Mathlib.Order.TypeTags
import Mathlib.Topology.Bornology.Basic
import Mathlib.Topology.Bornology.Constructions
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Induced
import Mathlib.Topology.EMetricSpace.Defs
import Mathlib.Topology.Instances.Int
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
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Tauto
import Mathlib.Data.Nat.Nth
import Lean.Elab.Tactic
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Multiset.Fold
import Mathlib.Logic.Nonempty
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Nat
import Batteries.Tactic.OpenPrivate

open private IsValidSearchFrom.splitFromSteps_eq_extend_split from Init.Data.String.Lemmas.Pattern.Split.Basic

open private splitFromSteps from Init.Data.String.Lemmas.Pattern.Split.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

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

-- source: Tile.ATAM.Advance
section

namespace Tile

namespace ATAM

variable {d : ℕ} {PortState : Type*}

/-- Stepping back along the opposite direction returns to where you were. -/
@[simp]
theorem nbr_nbr_opposite (q : Geometry.Position d) (e : Geometry.Direction d) :
    nbr (nbr q e) e.opposite = q := by
  simp only [nbr, Geometry.Position.translate, Geometry.Direction.step_opposite]
  ext i
  simp

variable {Label : Type*} [DecidableEq Label]

end ATAM

end Tile



end

-- source: Tile.Checker.FiniteSingletonTraceCertificate
section

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM

open Tile.Checker.FiniteSeed

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace PortIndex

variable (index : PortIndex d Label)

end PortIndex

namespace ExactSupport

variable {S : System d Label} {st : S.State}

variable {occupied : Finset (Geometry.Position d)}

end ExactSupport

namespace KernelSnapshot

@[simp] theorem replay_nil (snapshot : KernelSnapshot d Label) :
    replay snapshot [] = snapshot := rfl

@[simp] theorem replay_cons (snapshot : KernelSnapshot d Label)
    (row : SingletonRow d Label) (rest : List (SingletonRow d Label)) :
    replay snapshot (row :: rest) = replay (advance snapshot row) rest := rfl

end KernelSnapshot

@[simp]
theorem mem_directions (direction : Geometry.Direction d) :
    direction ∈ directions d := by
  rcases direction with ⟨axis, sign⟩
  cases sign <;> simp [directions]

namespace Move

end Move

namespace CertifiedTrace

variable {S : System d Label} {start : S.State}

variable {snapshot : KernelSnapshot d Label}

variable {rows : List (SingletonRow d Label)}

end CertifiedTrace

end Tile.Checker.FiniteSingletonTrace



end

-- source: Tile.Construction.Family.SelectKeyedRoute
section

set_option autoImplicit false

namespace Tile.Construction.Family.SelectKeyedRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Nonblank faces of a serial cell have one of its two endpoint provenances. -/
theorem serial_elim (a b : Direction 3 × Port) (d : Direction 3) (p : Port)
    (h : serial a b d = some p) :
    (d = a.1 ∧ p = a.2) ∨ (d = b.1 ∧ p = b.2) := by
  unfold serial at h
  split_ifs at h with ha hb
  · exact Or.inl ⟨ha, (Option.some.inj h).symm⟩
  · exact Or.inr ⟨hb, (Option.some.inj h).symm⟩

end Tile.Construction.Family.SelectKeyedRoute



end

-- source: Tile.Construction.Family.OwnedFrameTurn
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFrame

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Frames.Frozen

theorem turnJ_opp (j : Fin 4) (e : Direction 3) : turnJ j e.opposite = (turnJ j e).opposite :=
  QuarterTurn.rotateDirection_opposite _ _

theorem tile_face (j : Fin 4) (t : PhysicalTile 3 String) (e : Direction 3) :
    tile j t (turnJ j e) = (t e).map (label j) := by
  change (t ((turnJ j).symm ((turnJ j) e))).map (label j) = _
  rw [Equiv.symm_apply_apply]

theorem tile_face_opp (j : Fin 4) (t : PhysicalTile 3 String) (e : Direction 3) :
    tile j t (turnJ j e).opposite = (t e.opposite).map (label j) := by
  rw [← turnJ_opp, tile_face]

end Tile.Construction.Family.OwnedFrame



end

-- source: Tile.Construction.Select.StoreSpelling
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

section Replace

/-- A string avoiding the first byte of `pat` admits no start of `pat`. -/
theorem noStartIn_of_noByte {p pat : String} (h0 : 0 < pat.toByteArray.size)
    (hp : NoByte (pat.toByteArray[0]'h0) p) : NoStartIn p pat := by
  intro q hq
  refine ⟨0, h0, by omega, ?_⟩
  rw [getElem?_pos p.toByteArray _ (by omega), getElem?_pos pat.toByteArray _ h0]
  intro he
  exact hp q hq (Option.some.inj he)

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

/-- **Exactly one match.** If no match of `pat` starts in `A` or in `B`, then
`(A ++ (pat ++ B)).replace pat r = A ++ (r ++ B)`. -/
theorem replace_one (A pat B r : String) (hpat : pat ≠ "")
    (hA0 : 0 < A.utf8ByteSize) (hB0 : 0 < B.utf8ByteSize)
    (hA : NoStartIn A pat) (hB : NoStartIn B pat) :
    (A ++ (pat ++ B)).replace pat r = A ++ (r ++ B) := by
  let s := (A ++ (pat ++ B)).toSlice
  have he : s.copy = A ++ (pat ++ B) := String.copy_toSlice
  let bound := Slice.Pos.ofEqAppend he
  have he' : s.copy = (A ++ pat) ++ B := he.trans (String.append_assoc ..).symm
  let finish := Slice.Pos.ofEqAppend he'
  have hbf : bound ≤ finish := by
    change A.utf8ByteSize ≤ (A ++ pat).utf8ByteSize
    simp
  have hm : IsLongestMatchAt pat bound finish := by
    apply (ForwardStringSearcher.isLongestMatchAt_iff_extract hpat).mpr
    have hsplit := Slice.Pos.splits_ofEqAppend he'
    have hsplit0 := Slice.Pos.splits_ofEqAppend he
    have hc : (s.slice bound finish hbf).copy = pat := by
      have hh := slice_concat s s.startPos bound finish (Slice.Pos.startPos_le _) hbf
      rw [Slice.slice_startPos, Slice.slice_startPos, hsplit.copy_sliceTo_eq,
        hsplit0.copy_sliceTo_eq] at hh
      exact (String.append_right_inj A).mp hh
    simpa only [Slice.toByteArray_copy_slice] using congrArg String.toByteArray hc
  have hpre : s.startPos < bound := by
    change 0 < A.utf8ByteSize
    exact hA0
  have hpost : finish < s.endPos := by
    change (A ++ pat).utf8ByteSize < (A ++ (pat ++ B)).utf8ByteSize
    simp only [String.utf8ByteSize_append]
    omega
  have key0 : s.copy.toByteArray = A.toByteArray ++ (pat ++ B).toByteArray := by
    rw [he, String.toByteArray_append]
  have key1 : s.copy.toByteArray = (A ++ pat).toByteArray ++ B.toByteArray := by
    rw [he', String.toByteArray_append]
  have hno1 : ∀ q : s.Pos, s.startPos ≤ q → q < bound → ¬ MatchesAt pat q := by
    intro q _ hq
    have hq' : q.offset.byteIdx < A.toByteArray.size := hq
    apply noMatch_of_noStartIn pat hpat s A 0 hA _ q (Nat.zero_le _) (by omega)
    intro i hi
    rw [key0, Nat.zero_add,
      getElem?_pos (A.toByteArray ++ (pat ++ B).toByteArray) i
        (by rw [ByteArray.size_append]; omega),
      getElem?_pos A.toByteArray i hi, ByteArray.getElem_append_left hi]
  have hno2 : ∀ q : s.Pos, finish ≤ q → q < s.endPos → ¬ MatchesAt pat q := by
    intro q hq hqe
    have hqi : (A ++ pat).toByteArray.size ≤ q.offset.byteIdx := hq
    have hqe' : q.offset.byteIdx < (A ++ pat).toByteArray.size + B.toByteArray.size := by
      have : q.offset.byteIdx < (A ++ (pat ++ B)).utf8ByteSize := hqe
      simp only [String.utf8ByteSize_append, String.size_toByteArray] at this ⊢
      omega
    apply noMatch_of_noStartIn pat hpat s B _ hB _ q hqi hqe'
    intro i hi
    rw [key1, getElem?_pos ((A ++ pat).toByteArray ++ B.toByteArray) _
        (by rw [ByteArray.size_append]; omega),
      getElem?_pos B.toByteArray i hi, ByteArray.getElem_append_right (by omega)]
    congr 2
    omega
  have hv : IsValidSearchFrom pat s.startPos
      [.rejected s.startPos bound, .matched bound finish, .rejected finish s.endPos] := by
    apply IsValidSearchFrom.mismatched hpre
    · exact hno1
    · apply IsValidSearchFrom.matched hm
      apply IsValidSearchFrom.mismatched hpost
      · exact hno2
      · exact .endPos
  rw [replace_of_certificate (A ++ (pat ++ B)) pat r hpat _ hv]
  simp only [output, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
    chunk, String.append_empty]
  rw [← Slice.slice_eq_slice! (h := Std.le_of_lt hpre),
    ← Slice.slice_eq_slice! (h := Std.le_of_lt hpost), Slice.slice_startPos,
    Slice.slice_endPos, (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq,
    (Slice.Pos.splits_ofEqAppend he').copy_sliceFrom_eq]

end Replace

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Select.Transfer
section

set_option autoImplicit false

namespace Tile.Construction.Select.TraceTable

open Tile.Construction.Select.Select

end Tile.Construction.Select.TraceTable

namespace Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

namespace Data

section WithTable

variable (D : Data) (kt : List ℕ) (ot : List (List (Bool × ℕ)))

theorem withTable_slots : (D.withTable kt ot).slots = D.slots := rfl

end WithTable

namespace TablesAgree

variable {R : List ℕ} {D E : Data}

section Scan

variable {σ : Type} [DecidableEq σ]

end Scan

end TablesAgree

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.StoreSpellingClass
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.Construction.Family.SelectSpelling Tile.Construction.Prefix.Q6ECodebook

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

open Tile.Construction.Select.Select (Label)

theorem noStartIn_of_noByte' {p pat : String} (b : UInt8) (h0 : 0 < pat.toByteArray.size)
    (hb : pat.toByteArray[0]'h0 = b) (hp : NoByte b p) : NoStartIn p pat :=
  noStartIn_of_noByte h0 (hb ▸ hp)

theorem h0BF : 0 < "BF0".toByteArray.size := by decide

theorem hbBF : "BF0".toByteArray[0]'h0BF = 66 := by decide

/-- The side prefix `c43-r1-BFd` admits no start of `FUP0`. -/
theorem prefix_noFUP : ∀ n < 4, NoStartIn ("c43-r1-" ++ ("BF" ++ toString n)) "FUP0" := by
  decide +kernel

theorem pos_append_left {a : String} (b : String) (h : 0 < a.utf8ByteSize) :
    0 < (a ++ b).utf8ByteSize := by
  rw [String.utf8ByteSize_append]
  omega

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Select.Certificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by decide +kernel

end Tile.Construction.Select.Select.BF



end

-- source: Tile.Construction.Select.BF1eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF1e data is the `BF` stock with the BF1e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF1e.keyTable BF1e.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF.data_last

end Tile.Construction.Select.Select.BF1e



end

-- source: Tile.Construction.Select.BF0oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF0o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by decide +kernel

end Tile.Construction.Select.Select.BF0o



end

-- source: Tile.Construction.Select.BF2eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF2e data is the `BF` stock with the BF2e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF2e.keyTable BF2e.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF.data_last

end Tile.Construction.Select.Select.BF2e



end

-- source: Tile.Construction.Select.BF3eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF3e data is the `BF` stock with the BF3e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF3e.keyTable BF3e.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF.data_last

end Tile.Construction.Select.Select.BF3e



end

-- source: Tile.Construction.Select.BF1oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF1o data is the `BF0o` stock with the BF1o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF1o.keyTable BF1o.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF0o.data_last

end Tile.Construction.Select.Select.BF1o



end

-- source: Tile.Construction.Select.BF2oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF2o data is the `BF0o` stock with the BF2o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF2o.keyTable BF2o.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF0o.data_last

end Tile.Construction.Select.Select.BF2o



end

-- source: Tile.Construction.Select.BF3oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF3o data is the `BF0o` stock with the BF3o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF3o.keyTable BF3o.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF0o.data_last

end Tile.Construction.Select.Select.BF3o



end

-- source: Tile.Construction.Passes.Out.BtermLiftJCell
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute (xp xm yp ym zp zm)

theorem mem_dirs (d : Direction 3) : d ∈ dirs := by
  obtain ⟨a, s⟩ := d
  fin_cases a <;> cases s <;> simp [dirs, xp, xm, yp, ym, zp, zm]

end Tile.Construction.Passes.Out.BtermLiftJ



end

-- source: Tile.Construction.Family.SelectStock
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

theorem BF1e.slots_eq : BF1e.data.slots = BF.data.slots :=
  (congrArg Data.slots BF1e.data_eq).trans (Data.withTable_slots _ _ _)

theorem BF2e.slots_eq : BF2e.data.slots = BF.data.slots :=
  (congrArg Data.slots BF2e.data_eq).trans (Data.withTable_slots _ _ _)

theorem BF3e.slots_eq : BF3e.data.slots = BF.data.slots :=
  (congrArg Data.slots BF3e.data_eq).trans (Data.withTable_slots _ _ _)

theorem BF1o.slots_eq : BF1o.data.slots = BF0o.data.slots :=
  (congrArg Data.slots BF1o.data_eq).trans (Data.withTable_slots _ _ _)

theorem BF2o.slots_eq : BF2o.data.slots = BF0o.data.slots :=
  (congrArg Data.slots BF2o.data_eq).trans (Data.withTable_slots _ _ _)

theorem BF3o.slots_eq : BF3o.data.slots = BF0o.data.slots :=
  (congrArg Data.slots BF3o.data_eq).trans (Data.withTable_slots _ _ _)

end Tile.Construction.Select.Select

namespace Tile.Construction.Family.Select

open Tile.Construction.Select.Select

theorem evenData_slots : ∀ i : Fin 4, (evenData i).slots = BF.data.slots
  | 0 => rfl
  | 1 => BF1e.slots_eq
  | 2 => BF2e.slots_eq
  | 3 => BF3e.slots_eq

theorem oddData_slots : ∀ i : Fin 4, (oddData i).slots = BF0o.data.slots
  | 0 => rfl
  | 1 => BF1o.slots_eq
  | 2 => BF2o.slots_eq
  | 3 => BF3o.slots_eq

end Tile.Construction.Family.Select



end

-- source: Tile.Construction.Select.SpellInj
section

set_option autoImplicit false

namespace Tile.Construction.Select.SpellInj

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.StoreSpelling

open Tile.Construction.Prefix.Q6ECodebook (asciiDecode)

open Tile.Construction.Select.Select (Label)

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

/-- A piece admitting no start, then a piece with no occurrence. -/
theorem noOcc_append {p q pat : String} (hp : NoStartIn p pat) (hq : NoOcc q pat) :
    NoOcc (p ++ q) pat := by
  intro i hi hlen
  simp only [String.toByteArray_append, ByteArray.size_append] at hi hlen ⊢
  by_cases h : i < p.toByteArray.size
  · obtain ⟨k, hk, hik, hne⟩ := hp i h
    refine ⟨k, hk, ?_⟩
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      ByteArray.getElem_append_left hik]
    rwa [getElem?_pos p.toByteArray _ hik] at hne
  · obtain ⟨k, hk, hne⟩ := hq (i - p.toByteArray.size) (by omega) (by omega)
    refine ⟨k, hk, ?_⟩
    have hik : i - p.toByteArray.size + k < q.toByteArray.size := by omega
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      ByteArray.getElem_append_right (by omega)]
    rw [getElem?_pos q.toByteArray _ hik] at hne
    have he : i + k - p.toByteArray.size = i - p.toByteArray.size + k := by omega
    simp only [he]
    exact hne

/-- **No match** (weak form of `replace_none`). -/
theorem replace_none_occ (s pat r : String) (hpat : pat ≠ "") (hs0 : 0 < s.utf8ByteSize)
    (hn : NoOcc s pat) : s.replace pat r = s := by
  have hlt : s.toSlice.startPos < s.toSlice.endPos := by
    simpa [Slice.Pos.lt_iff, Pos.Raw.lt_iff] using hs0
  have valid : IsValidSearchFrom pat s.toSlice.startPos
      [.rejected s.toSlice.startPos s.toSlice.endPos] := by
    apply IsValidSearchFrom.mismatched hlt
    · intro q _ hq hm
      have hq' : q.offset.byteIdx < s.utf8ByteSize := hq
      obtain ⟨hlen, hb⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hm
      have hlen' : q.offset.byteIdx + pat.toByteArray.size ≤ s.toByteArray.size := by
        simpa using hlen
      obtain ⟨k, hk, hne⟩ := hn q.offset.byteIdx (by simpa using hq') hlen'
      have h2 : s.toSlice.copy.toByteArray[q.offset.byteIdx + k]? = pat.toByteArray[k]? := by
        rw [getElem?_pos s.toSlice.copy.toByteArray _ (by omega),
          getElem?_pos pat.toByteArray _ hk, hb k hk]
      rw [String.copy_toSlice] at h2
      exact hne h2
    · exact .endPos
  rw [replace_of_certificate s pat r hpat _ valid]
  simp only [output, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
    chunk, String.append_empty]
  rw [← Slice.slice_eq_slice! (h := Std.le_of_lt hlt)]
  simp

/-- The side spelling of `c43-r1-BF0 ++ T`. -/
theorem side_tail (k : Fin 4) (T : String) (hT0 : 0 < T.utf8ByteSize) (hB : NoByte 66 T)
    (hF : NoOcc T "FUP0") :
    sideSpell k ("c43-r1-BF0" ++ T) = "c43-r1-" ++ (("BF" ++ toString k.val) ++ T) := by
  unfold sideSpell
  rw [show ("c43-r1-BF0" : String) = "c43-r1-" ++ "BF0" by decide, String.append_assoc,
    replace_one "c43-r1-" "BF0" T _ (by decide) (by decide) hT0 (by decide +kernel)
      (noStartIn_of_noByte' 66 h0BF hbBF hB)]
  apply replace_none_occ _ "FUP0" _ (by decide) (pos_append_left _ (by decide))
  rw [← String.append_assoc]
  exact noOcc_append (prefix_noFUP k.val k.isLt) hF

end Tile.Construction.Select.SpellInj



end

-- source: Tile.Construction.Passes.Out.BtermLiftJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute

/-- **Every face of the reference stock is either the receiving face of its
port or points the opposite way.**  The source paths are serial: a port is
carried on exactly one receiving face (`inDir`, by the role `recvR`), and every
other occurrence is a producing face pointing `(inDir p).opposite`. -/
theorem face_spec (t : RT) (e : Direction 3) (p : Port) (h : tileOf t e = some p) :
    (t = recvR p ∧ e = inDir p) ∨ e = (inDir p).opposite := by
  cases t with
  | lu =>
    simp only [tileOf, luTile] at h
    split_ifs at h with he
    cases h
    exact Or.inl ⟨rfl, he⟩
  | stand =>
    simp only [tileOf, standTile] at h
    split_ifs at h with he
    cases h
    right
    rw [he]
    rfl
  | role r =>
    cases r with
    | tailRest i =>
      rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨he, hp⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · right
        unfold outgoing at he hp
        split_ifs at he hp with hi
        · subst he hp; simp [inDir]
        · subst he hp; rfl
    | tailFork =>
      simp only [tileOf, sourceFaces] at h
      split_ifs at h with h1 h2 h3 <;> cases h
      · exact Or.inl ⟨rfl, h1⟩
      · right; rw [h2]; rfl
      · right; rw [h3]; rfl
    | middleFork =>
      simp only [tileOf, sourceFaces] at h
      split_ifs at h with h1 h2 h3 <;> cases h
      · exact Or.inl ⟨rfl, h1⟩
      · right; rw [h2]; rfl
      · right; rw [h3]; rfl
    | lower ph i =>
      rcases serial_elim _ _ _ _ h with ⟨he, hp⟩ | ⟨he, hp⟩
      · left
        unfold incoming at he hp
        split_ifs at he hp with hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          exact Fin.ext hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          ext; simp; omega
      · right
        unfold outgoing at he hp
        split_ifs at he hp with hi
        · subst he hp; simp [inDir]
        · subst he hp; rfl
    | west i =>
      rcases serial_elim _ _ _ _ h with ⟨he, hp⟩ | ⟨he, hp⟩
      · left
        unfold incoming at he hp
        split_ifs at he hp with hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          exact Fin.ext hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          ext; simp; omega
      · right
        unfold outgoing at he hp
        split_ifs at he hp with hi
        · subst he hp; rfl
        · subst he hp; rfl
    | head i =>
      rcases serial_elim _ _ _ _ h with ⟨he, hp⟩ | ⟨he, hp⟩
      · left
        unfold incoming at he hp
        split_ifs at he hp with hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          exact Fin.ext hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          ext; simp; omega
      · right
        unfold outgoing at he hp
        split_ifs at he hp with hi
        · subst he hp; simp [inDir]
        · subst he hp; rfl

section Good

variable {L : Type} [DecidableEq L] (S : System 3 L)

variable {S}

end Good

theorem tailPiece_cons : tailPiece = ((0, 2, 1), .role (.tailRest 0)) :: tailPiece.tail := rfl

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

end Tile.Construction.Passes.Out.BtermLiftJ



end

-- source: Tile.Construction.Passes.Cbp.Level
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Level

namespace Tile.Construction.Passes.Cbp.Level.Boxes

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

open Tile.Checker.SegmentBoxes (Box Cover cornerBoxes polyline)

open Tile.Geometry.Segments (axisSegment polyFrom)

/-- The installed station coordinates are the interpolation of their corners.
This equality preserves the installed slots, including the odd elbow. -/
theorem slotPts_polyline (odd b bp : Bool) :
    slotPts 0 odd b bp = polyline (stationCorners odd b bp) := by
  cases odd <;> cases b <;> cases bp <;> rfl

end Tile.Construction.Passes.Cbp.Level.Boxes

namespace Tile.Construction.Passes.Cbp.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Level

namespace Tile.Construction.Passes.Cbp.Level.Boxes

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Level.Boxes

namespace Tile.Construction.Passes.Cbp.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Level



end

-- source: Tile.Construction.Select.SlotGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Select.SlotGeometry

open Tile.Geometry Tile.Construction.Select.Select

open Tile.Construction.Passes.Cbp.Level (toPt slotPts)

open Tile.Construction.Passes.Cbp.Level.Boxes (stationCorners readerCorners storeCorners guideCorners slotPts_polyline)

open Tile.Construction.Passes.Cbp.Elbow (elbowSlots storeMatch saKind elbowKind sbKind)

open Tile.Geometry.Segments (polyline pieceBoxes InReg covers_polyline PointOff)

theorem toPt_pos (x y z : ℤ) : toPt (pos x y z) = (x, y, z) := by
  simp [toPt, pos]

theorem toPt_inj {p q : Position 3} (h : toPt p = toPt q) : p = q := by
  simp only [toPt, Prod.mk.injEq] at h
  funext i
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2

end Tile.Construction.Select.SlotGeometry



end

-- source: Tile.Construction.Intake.DeliveryLinkTypes
section

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryLinks

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame)

theorem place_step (f : NativeFrame) (p : Position 3) (e : Direction 3) :
    f.place (Position.translate e.step p) =
      Position.translate (Tile.Construction.Family.OwnedFrame.turnJ f.turn e).step (f.place p) := by
  unfold NativeFrame.place
  rw [QuarterTurn.rotate_step]
  show f.origin + ((QuarterTurn.rotateDirection _ e).step + _) =
    (QuarterTurn.rotateDirection _ e).step + (f.origin + _)
  exact add_left_comm _ _ _

end Tile.Construction.Intake.DeliveryLinks



end

-- source: Tile.Construction.Platform.Platform
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Platform.Platform

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Family.Inventory.stock starInventory E N

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

theorem platform_glue : platform.glue = Tile.Construction.Platform.TileNumbering.glue := rfl

end Tile.Construction.Platform.Platform



end

end

-- source: Tile.Construction.Passes.Tdn.RouteJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.RouteJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1J (Pt relabel relabelMove)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR serialTileR serialPieceR tailPieceR tailForkTileR lowerPieceR westTileR westPieceR middleForkTileR headPieceR MoveR setFaceR)

section Shear

end Shear

section LocalCheck

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (P3 dirTo)

end LocalCheck

section RouteRef

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs)

open Tile.Construction.Passes.Lift.Lift1J (tileEqB)

end RouteRef

section BlockGood

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv P blk GoodRoute GoodStep)

variable {L' : Type} [DecidableEq L']

end BlockGood

section Assemble

attribute [local irreducible] eT eLo eW eH luE TR LoR WR HR

open Tile.Construction.Passes.Out.BtermLiftJ (P blk GoodRoute)

variable {L' : Type} [DecidableEq L']

theorem sh32_zero : sh32 0 = 0 := by simp [sh32]

section Generic

variable (S : System 3 L') (M : PhysicalTile 3 LR → PhysicalTile 3 L')
  (lo : Bool → List EntR) (w h : List EntR) (lu : EntR) (n : ℕ)
  (hLo : ∀ f s, GoodRoute S (BR n) (P ((31, 8, 5) + s))
    ((lo f).map (mvS M s) ++ [mvS M s (headE w)]))
  (hWc : ∀ m : ℕ, 1 ≤ m → m < n → GoodRoute S (BR n) (P ((30, 8, 5) + sh32 (m : ℤ)))
    (w.map (mvS M (sh32 (m : ℤ))) ++ [mvS M (sh32 ((m : ℤ) - 1)) (headE (lo false))]))
  (hWl : GoodRoute S (BR n) (P ((30, 8, 5) + sh32 0))
      (w.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) (headE h)]))
  (hH : GoodRoute S (BR n) (P ((-1, 8, 5) + sh32 0))
      (h.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) lu]))
  (eLo : ∀ f, (lo f).getLast?.map EntR.c = some (30, 8, 5))
  (eWl : w.getLast?.map EntR.c = some (-1, 8, 5))
  (nW : w ≠ []) (nH : h ≠ []) (nLo : ∀ f, lo f ≠ [])

include hLo hWc hWl hH eLo eWl nW nH nLo

end Generic

end Assemble

section Geometry

open Tile.Construction.Passes.Out.BtermLiftJ (P)

attribute [local irreducible] cT cS cH

end Geometry

section RouteJ

open Tile.Construction.Passes.Out.BtermLiftJ (P)

variable {L' : Type} [DecidableEq L']

end RouteJ

section Roles

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints headPoints)

open Tile.Construction.Passes.Tdm.RouteOrder (tailRoles lowerFirstRoles lowerMiddleRoles westRoles headRoles firstBlock middleBlock routeRoleOrder expandRole shearedRoleOrder)

open Tile.Construction.Passes.Tdm.RouteFamily (Role)

open Tile.Construction.Passes.Tdm.RouteShear (ShearedRole Crossing)

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs)

theorem tileEqR_sound {t t' : PhysicalTile 3 LR} (h : tileEqR t t' = true) : t = t' := by
  funext e
  have := (List.all_eq_true.mp h) e (mem_dirs e)
  simpa using this

end Roles

section HeadCells

open Tile.Construction.Native.KeyParams (markerIdx)

open Tile.Construction.Native.KeyData (gateIdx)

theorem gateB_true : gateB = true := by decide +kernel

/-- **The gate (the last head role) is the last entry of the head block**, at
the local cell `(-1, 18, -7)`. -/
theorem gate_ent : ∃ en, eH.getLast? = some en ∧ en.c = (-1, 18, -7) ∧
    en.t = roleTileL (.base (.head gateIdx)) := by
  have h := gateB_true
  unfold gateB at h
  cases hl : eH.getLast? with
  | none => rw [hl] at h; exact absurd h (by simp)
  | some en =>
    rw [hl] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨en, rfl, h.1, tileEqR_sound h.2⟩

end HeadCells

section RouteRoles

open Tile.Construction.Passes.Tdm.RouteOrder (shearedRoleOrder)

variable {L' : Type} [DecidableEq L']

end RouteRoles

section Frame

open Tile.Construction.Family.FamNativeIntake (AffineFrame)

open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN tdnDriverS globSys t0Tile exitTile)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Driver (Driver)

open Tile.Construction.Passes.Choice (mapMoveR)

variable {L' : Type} [DecidableEq L'] {U : System 3 L'}

end Frame

end Tile.Construction.Passes.Tdn.RouteJ



end

-- source: Tile.Construction.Orientation.SelectInput
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectInput

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Native.SelectClassifier

open Tile.Construction.Labels.SelExhaustion

open Tile.Construction.Select.BondGraph

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows

/-- A generic list search finds its unique satisfying member. No concrete
list or decision table is evaluated. -/
theorem find_unique {α : Type*} (p : α → Bool) (e : α) :
    ∀ l : List α, e ∈ l → p e = true →
      (∀ a, p a = true → a = e) → l.find? p = some e := by
  intro l
  induction l with
  | nil => intro hm _ _; cases hm
  | cons a l ih =>
      intro hm hp hu
      cases hpa : p a with
      | false =>
          have hm' : e ∈ l := by
            rcases List.mem_cons.mp hm with he | he
            · subst a
              rw [hpa] at hp
              cases hp
            · exact he
          simpa [List.find?_cons, hpa] using ih hm' hp hu
      | true =>
          have he : a = e := hu a hpa
          subst a
          simp only [List.find?_cons, hp]

/-- The existing routeDirection search returns the actual unit direction.
Injectivity is a coordinate argument, not a finite shape computation. -/
theorem routeDirection_nbr (p : Position 3) (e : Direction 3) :
    routeDirection p (nbr p e) = e := by
  have hu : ∀ d : Direction 3, decide (nbr p d = nbr p e) = true → d = e := by
    intro d hd
    have heq : nbr p d = nbr p e := of_decide_eq_true hd
    apply Direction.step_injective
    funext axis
    have h := congrFun heq axis
    simp only [nbr, Position.translate_apply] at h
    omega
  have hf := find_unique (fun d : Direction 3 => decide (nbr p d = nbr p e)) e
    (directions 3) (mem_directions e) (by simp) hu
  unfold routeDirection
  rw [hf] <;> rfl

/-- The source route direction is characterized by any proved unit step. -/
theorem routeDirection_eq_of_nbr (p q : Position 3) (e : Direction 3)
    (h : nbr p e = q) : routeDirection p q = e := by
  rw [← h]
  exact routeDirection_nbr p e

end Tile.Construction.Orientation.SelectInput



end

-- source: Tile.Construction.Platform.Construction
section

set_option autoImplicit false

namespace Tile.Construction.Platform.Construction

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

open Tile.Construction.Model.Witness

open Tile.Construction.Native.CommitDecoder

open Tile.Construction.Seed.MacroSeedValid

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)
  (hseed : code.seed.length = 1) (scalePred : Nat) (decoder : List (Option Nat))

theorem simulator_glue : (simulator code hcode hseed scalePred decoder).glue =
    Tile.Construction.Platform.TileNumbering.glue := by
  change Tile.Construction.Platform.Platform.platform.glue =
      Tile.Construction.Platform.TileNumbering.glue
  exact Tile.Construction.Platform.Platform.platform_glue

end Tile.Construction.Platform.Construction



end

-- source: Tile.Construction.Passes.Out.OutgoingSource
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

/-- Choice and deterministic sources use the same suffix-indexed pitch.
Only the origin recursion and the literal source shifts are unfolded. -/
theorem cbp_driver_origin_eq (side : Fin 4) (odd : Bool) (n : Nat) :
    (cbpData side odd).driver.origin n =
      (Tile.Construction.Passes.Delay.Driver.driver .D .even).origin n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change Position.translate (pos (-32) 0 0) ((cbpData side odd).driver.origin n) =
        Position.translate (pos (-32) 0 0)
            ((Tile.Construction.Passes.Delay.Driver.driver .D .even).origin n)
      exact congrArg (Position.translate (pos (-32) 0 0)) ih

theorem cbpStationOrigin_eq (side : Fin 4) (odd : Bool) (length column : Nat) :
    cbpStationOrigin side odd length column = columnOrigin length column := by
  simp only [cbpStationOrigin,columnOrigin,stationOrigin,cbp_driver_origin_eq]

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.Dispatch

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource.Dispatch

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticF

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

end Tile.Construction.Passes.Out.OutgoingSource.StaticF

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticReturn

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Passes.Out.OutgoingSource.StaticReturn

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Simulation

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

end Tile.Construction.Passes.Out.OutgoingSource.PaperStatic



end

-- source: Tile.Construction.Passes.Out.Slots
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingSource

theorem cbpData_slots (side : Fin 4) (odd : Bool) :
    (cbpData side odd).slots = (cbpData 0 odd).slots := by
  cases odd
  · show (Tile.Construction.Family.Select.evenData side).slots =
      (Tile.Construction.Family.Select.evenData 0).slots
    rw [Tile.Construction.Family.Select.evenData_slots side,
        Tile.Construction.Family.Select.evenData_slots 0]
  · show (fun b bp => Tile.Construction.Passes.Cbp.Elbow.elbowSlots
      ((Tile.Construction.Family.Select.oddData side).slots b bp)) =
      fun b bp => Tile.Construction.Passes.Cbp.Elbow.elbowSlots
          ((Tile.Construction.Family.Select.oddData 0).slots b bp)
    rw [Tile.Construction.Family.Select.oddData_slots side,
        Tile.Construction.Family.Select.oddData_slots 0]

end Tile.Construction.Passes.Out.OutgoingSource



end

-- source: Tile.Construction.Orientation.Projection
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Projection

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Platform.Construction.simulator

/-- Positive R5 contact carries one common, nonblank physical label. -/
theorem positive_faces (u v : PhysicalTile 3 String) (e : Direction 3)
    (h : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw u v e) :
    ∃ label : String, u e = some label ∧ v e.opposite = some label := by
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (u e) (v e.opposite) at h
  obtain ⟨label,hu,hv,_⟩ := (GluePhysics.bond_pos_iff _ _ _).mp h
  exact ⟨label,hu,hv⟩

section Projection

variable {Source : Type}
    (sourceTile : Source → Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile)
  (sourcePred : Source → Direction 3)

end Projection

end Tile.Construction.Orientation.Projection



end

-- source: Tile.Construction.Passes.Cbp.Keys
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.Keys

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

open Tile.Construction.Platform.StaticContracts

open Tile.Construction.Select.Select (Data)

theorem installed_liveKeys (side : Fin 4) (odd : Bool) :
    (cbpData side odd).liveKeys = [0,1,2,3] := by
  fin_cases side <;> cases odd <;> rfl

end Tile.Construction.Passes.Cbp.Keys



end

-- source: Tile.Construction.Return.KeyedReturnLinks
section

set_option autoImplicit false

namespace Tile.Construction.Return.KeyedReturnLinks

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace (PhysicalMove PhysicalTile)

open Tile.Construction.Intake.DeliveryLinks

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin StringMove)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit Root keyId SourcePiece)

open Tile.Construction.Family.SelectKeyedRoute (Port Key Role)

open Tile.Construction.Transport.TrunkTraces (phaseTrace phaseExit)

/-- The first body cell is the tail cell `(0,2,1)` of the last station. -/
theorem bodyM_cons (m : Nat) : ∃ C, Tile.Construction.Passes.Out.BtermLiftJ.bodyM m =
    Tile.Construction.Passes.Out.BtermLiftJ.toMove (Tile.Construction.Passes.Out.BtermLiftJ.sh
        (m + 1))
      ((0, 2, 1), .role (.tailRest 0)) :: C :=
  ⟨_, by
    rw [Tile.Construction.Passes.Out.BtermLiftJ.bodyM,
        Tile.Construction.Passes.Out.BtermLiftJ.tailPiece_cons]
    rfl⟩

section Spell

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

theorem nativeSpell_zero (odd : Bool) (c : Nat) (b : Bool) (T : String)
    (h : (if odd then Tile.Construction.Family.SelectSpelling.oddTemplates
      else Tile.Construction.Family.SelectSpelling.evenTemplates)[c]? = some (0, b, T)) :
    Tile.Construction.Family.SelectSpelling.nativeSpell? odd (c, []) = some T := by
  unfold Tile.Construction.Family.SelectSpelling.nativeSpell?
  dsimp only
  rw [h]
  rfl

/-- The key-head classes `keyId key` of the exporter's template table: arity zero, the side-`0` prefix
and the structural text (one lookup per parity and key). -/
theorem tail_template (odd : Bool) (key : Key) :
    (if odd then Tile.Construction.Family.SelectSpelling.oddTemplates
      else Tile.Construction.Family.SelectSpelling.evenTemplates)[keyId key]? =
      some (0, false, "c43-r1-BF0" ++ tailText odd key) := by
  cases odd <;> cases key <;> decide +kernel

/-- The side-free string facts of the text: nonempty, no `B`, no `FUP0` inside. -/
theorem tailText_ok (odd : Bool) (key : Key) :
    0 < (tailText odd key).utf8ByteSize ∧
      Tile.Construction.Select.StoreSpelling.NoByte 66 (tailText odd key) ∧
      Tile.Construction.Select.SpellInj.NoOcc (tailText odd key) "FUP0" := by
  cases odd <;> cases key <;> decide +kernel

/-- **The key heads' `+z` labels** are the keyed returns' spelled `tailEdge 0`. -/
theorem spell_head (side : Fin 4) (odd : Bool) (key : Key) :
    Tile.Construction.Family.SelectSpelling.spell side (odd, (keyId key, [])) =
      Tile.Construction.Family.SelectKeyedRoute.spell side odd key (.tailEdge 0) := by
  have htoString : ∀ s : String, toString s = s := fun _ => rfl
  obtain ⟨h0, hB, hF⟩ := tailText_ok odd key
  change Tile.Construction.Family.SelectSpelling.sideSpell side
    ((Tile.Construction.Family.SelectSpelling.nativeSpell? odd (keyId key, [])).getD _) = _
  rw [nativeSpell_zero odd (keyId key) false _ (tail_template odd key), Option.getD_some,
    Tile.Construction.Select.SpellInj.side_tail side _ h0 hB hF]
  unfold Tile.Construction.Family.SelectKeyedRoute.spell
  simp only [htoString]
  rw [← show ("c43-r1-" : String) ++ "BF" = "c43-r1-BF" by decide]
  unfold tailText
  repeat rw [String.append_assoc]

end Spell

/-- The key head's `+z` face is `(key, [])`. -/
theorem head_face (side : Fin 4) (odd : Bool) (key : Key) :
    (cbpData side odd).head (keyId key) Tile.Construction.Family.SelectKeyedRoute.zp =
      some (keyId key, []) := by
  fin_cases side <;> cases odd <;> cases key <;> decide +kernel

/-- The key head's `+z` face is the spelled `tailEdge 0` of the keyed return of that key. -/
theorem head_zp (side : Fin 4) (odd : Bool) (key : Key) :
    ((cbpData side odd).head (keyId key) Tile.Construction.Family.SelectKeyedRoute.zp).map
        (fun l => Tile.Construction.Family.SelectSpelling.spell side (odd, l)) =
      some (Tile.Construction.Family.SelectKeyedRoute.spell side odd key (.tailEdge 0)) := by
  rw [head_face, Option.map_some, spell_head]

/-- The first tail cell receives `tailEdge 0` on `-z`. -/
theorem tail0_zm :
    Tile.Construction.Passes.Out.BtermLiftJ.tileOf (.role (.tailRest 0))
      Tile.Construction.Family.SelectKeyedRoute.zm = some (.tailEdge 0) := by decide

theorem cbp_origin (side : Fin 4) (odd : Bool) (n : Nat) :
    (cbpData side odd).driver.origin n = Tile.Checker.TreeStock.pos (-32 * (n : Int)) 0 0 := by
  induction n with
  | zero =>
    change (0 : Position 3) = Tile.Checker.TreeStock.pos (-32 * (0 : Int)) 0 0
    funext axis
    fin_cases axis <;> simp [Tile.Checker.TreeStock.pos]
  | succ n ih =>
    change Position.translate (Tile.Construction.Select.Select.pos (-32) 0 0)
      ((cbpData side odd).driver.origin n) = _
    rw [ih]
    funext axis
    fin_cases axis <;>
      simp [Position.translate, Tile.Checker.TreeStock.pos,
          Tile.Construction.Select.Select.pos] <;> omega

theorem origin_val (side : Fin 4) (odd : Bool) (len c : Nat) (hc : c < len) :
    cbpStationOrigin side odd len c = Tile.Checker.TreeStock.pos (32 * (c : Int)) 0 0 := by
  simp only [cbpStationOrigin, cbp_origin]
  funext axis
  fin_cases axis <;> simp [Position.translate, Tile.Checker.TreeStock.pos] <;> omega

theorem getElem_zero_of_eq {α : Type} {l : List α} {y : α} {rest : List α} (h : l = y :: rest)
    (hl : 0 < l.length) : l[0]'hl = y := by
  subst h; rfl

end Tile.Construction.Return.KeyedReturnLinks



end

-- source: Tile.Construction.Return.KeyedFibre
section

set_option autoImplicit false

namespace Tile.Construction.Return.KeyedFibre

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.SelectKeyedRoute (Port Key Role spell launchSpell stem keyName parityName phaseName)

section Station

open Tile.Construction.Family.SelectSpelling (nativeSpell? evenTemplates oddTemplates keyNames stationNames evenPrivate oddPrivate)

open Tile.Construction.Select.Select

theorem even_extras_check (k : Fin 4) :
    (Tile.Construction.Family.Select.evenData k).extras.all (fun v =>
      (Tile.Checker.FiniteSingletonTrace.directions 3).all fun q => extraFace 37 q (v q)) =
          true := by
  fin_cases k <;> decide +kernel

theorem odd_extras_check (k : Fin 4) :
    (Tile.Construction.Family.Select.oddData k).extras.all (fun v =>
      (Tile.Checker.FiniteSingletonTrace.directions 3).all fun q => extraFace 42 q (v q)) =
          true := by
  fin_cases k <;> decide +kernel

theorem even_extras_ok (k : Fin 4) :
    ∀ v ∈ (Tile.Construction.Family.Select.evenData k).extras, ∀ q, extraFace 37 q (v q) =
        true := by
  intro v hv q
  have h := List.all_eq_true.mp (even_extras_check k) v hv
  exact List.all_eq_true.mp h q (Tile.Checker.FiniteSingletonTrace.mem_directions q)

theorem odd_extras_ok (k : Fin 4) :
    ∀ v ∈ (Tile.Construction.Family.Select.oddData k).extras, ∀ q, extraFace 42 q (v q) = true := by
  intro v hv q
  have h := List.all_eq_true.mp (odd_extras_check k) v hv
  exact List.all_eq_true.mp h q (Tile.Checker.FiniteSingletonTrace.mem_directions q)

end Station

section Fibre

open Tile.Construction.Select.Select

open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

end Fibre

end Tile.Construction.Return.KeyedFibre



end

-- source: Tile.Construction.Invariant.ParentPresent
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.ParentPresent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

variable (htemp : code.temperature = 1)

include htemp

omit htemp in
/-- A raw parent which is a birth is that very occurrence. -/
theorem parentOf_node (raw : RawSkeleton history) {parent child : history.NonseedOccurrence}
    (h : ParentOf raw parent child) :
    (raw.parent child).atom.position = (history.placement parent).position ∧
      (raw.parent child).atom.tile = (history.placement parent).tile := by
  have hb := (raw.parent child).atom.bound
  unfold ParentOf at h
  rw [h] at hb
  change history.lookup (history.rank parent) = _ at hb
  rw [history.lookup_rank parent] at hb
  simp only [Option.some.injEq, Prod.mk.injEq] at hb
  exact ⟨hb.1.symm, hb.2.symm⟩

end

end Tile.Construction.Invariant.ParentPresent



end

-- source: Tile.Construction.Tower.PredCell
section

set_option autoImplicit false

namespace Tile.Construction.Tower.PredCell

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem lastCell_of_last {fallback : Position 3}
    {l : List Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (i : Fin l.length) (h : i.val + 1 = l.length) : lastCell fallback l = (l.get i).1 := by
  unfold lastCell
  rw [List.getLast?_eq_getElem?]
  have hi : l.length - 1 = i.val := by omega
  rw [hi, List.getElem?_eq_getElem i.isLt]
  rfl

theorem get_val_congr {α : Type} {l : List α} {i j : Fin l.length} (h : i.val = j.val) :
    l.get i = l.get j :=
  congrArg l.get (Fin.ext h)

theorem predCell_mem_Blk (s : AuthSource code hcode hseed) : s.predCell ∈ s.Blk :=
  List.mem_cons_self

theorem q6_lastCell (context : ReceiverContext code) (c c' : Fin context.original.bits.length)
    (h : c'.val = c.val) (i : Fin (context.q6Moves c).length)
    (hi : i.val + 1 = (context.q6Moves c).length) (fallback : Position 3) :
    lastCell fallback (context.q6Moves c') = ((context.q6Moves c).get i).1 := by
  obtain rfl : c' = c := Fin.ext h
  exact lastCell_of_last i hi

theorem probe_lastCell (context : ReceiverContext code) (r r' : Fin (context.height + 1))
    (h : r'.val = r.val) (i : Fin (context.probeMoves hcode hseed r).length)
    (hi : i.val + 1 = (context.probeMoves hcode hseed r).length) (fallback : Position 3) :
    lastCell fallback (context.probeMoves hcode hseed r') =
      ((context.probeMoves hcode hseed r).get i).1 := by
  obtain rfl : r' = r := Fin.ext h
  exact lastCell_of_last i hi

theorem reset_lastCell (context : ReceiverContext code) (r r' : Fin context.height)
    (h : r'.val = r.val) (i : Fin (context.resetMoves hcode hseed r).length)
    (hi : i.val + 1 = (context.resetMoves hcode hseed r).length) (fallback : Position 3) :
    lastCell fallback (context.resetMoves hcode hseed r') =
      ((context.resetMoves hcode hseed r).get i).1 := by
  obtain rfl : r' = r := Fin.ext h
  exact lastCell_of_last i hi

/-- **PC along a receiver edge.** -/
theorem receiver_edge_predCell {context : ReceiverContext code}
    {before after : ReceiverRole hcode hseed context} (h : ReceiverEdge before after) :
    before.move.1 = receiverPred context after := by
  cases h with
  | q6 c i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | q6Column c d i j column last first =>
    rw [receiverPred, dif_neg (by omega), dif_pos (by omega)]
    exact (q6_lastCell context c _ (by simp only; omega) i last _).symm
  | q6Chain c i j column last first =>
    rw [receiverPred, dif_neg (by omega), dif_pos (by omega)]
    exact (q6_lastCell context c _ (by simp only; omega) i last _).symm
  | chain i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | chainProbe i row j last zero first =>
    rw [receiverPred, dif_neg (by omega), dif_neg (by omega)]
    exact (lastCell_of_last i last).symm
  | probe row i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | probeReset row reset i j same last first =>
    rw [receiverPred, dif_neg (by omega)]
    exact (probe_lastCell context row _ (by simp only; omega) i last _).symm
  | reset row i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | resetProbe reset row i j next last first =>
    rw [receiverPred, dif_neg (by omega), dif_pos (by omega)]
    exact (reset_lastCell context reset _ (by simp only; omega) i last _).symm
  | probeApex row i apex terminal last first =>
    rw [receiverPred, dif_neg (by omega)]
    exact (probe_lastCell context row _ (by simp only; omega) i last _).symm
  | apex i j next =>
    rw [receiverPred, dif_pos (by omega)]
    have hij : (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin 55) = i := Fin.ext (by simp only; omega)
    rw [hij]
    rfl
  | claim i tip =>
    rw [receiverPred]
    have hi : i = (⟨54, by omega⟩ : Fin 55) := Fin.ext tip
    rw [hi]
    rfl
  | claimRet i first =>
    rw [receiverPred, dif_neg (by omega)]
    rfl
  | ret i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | retCd i j last first =>
    rw [receiverPred, dif_neg (by omega)]
    exact (lastCell_of_last i last).symm
  | cd i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))

/-- A list equality transports `get` at equal indices. -/
theorem get_congr_list {α : Type} {l l' : List α} (h : l = l') (i : Fin l.length)
    (j : Fin l'.length) (hij : i.val = j.val) : l.get i = l'.get j := by
  subst h
  exact congrArg _ (Fin.ext hij)

theorem getLast?_cons_ne {α : Type} (a : α) {l : List α} (hl : l ≠ []) :
    (a :: l).getLast? = l.getLast? := by
  cases l with
  | nil => exact absurd rfl hl
  | cons b l => rw [List.getLast?_cons_cons]

theorem elbow_ne_nil (b : Tile.Construction.Select.Select.Slot)
    (l : List Tile.Construction.Select.Select.Slot) :
    Tile.Construction.Passes.Cbp.Elbow.elbowSlots (b :: l) ≠ [] := by
  match l with
  | [] => simp [Tile.Construction.Passes.Cbp.Elbow.elbowSlots]
  | [c] => simp [Tile.Construction.Passes.Cbp.Elbow.elbowSlots]
  | c :: d :: rest =>
    rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots]
    split <;> simp

theorem cell_cons_last (rest : List Tile.Construction.Select.Select.Slot)
    (z z' : Tile.Construction.Select.Select.Slot)
    (h : z.1 = z'.1) :
    ((z :: rest).getLast?).map Prod.fst = ((z' :: rest).getLast?).map Prod.fst := by
  cases rest with
  | nil => simp [h]
  | cons r rs => rw [List.getLast?_cons_cons, List.getLast?_cons_cons]

/-- The elbow rewrite keeps the cell of the last slot. -/
theorem elbow_last_cell : ∀ xs : List Tile.Construction.Select.Select.Slot,
    ((Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs).getLast?).map Prod.fst =
        (xs.getLast?).map Prod.fst
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | a :: b :: c :: rest => by
    by_cases hit : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_pos hit, List.getLast?_cons_cons,
        List.getLast?_cons_cons,
        List.getLast?_cons_cons, List.getLast?_cons_cons]
      exact cell_cons_last rest _ _ rfl
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_neg hit,
        getLast?_cons_ne a (elbow_ne_nil b (c :: rest)),
        List.getLast?_cons_cons]
      exact elbow_last_cell (b :: c :: rest)

/-- **Every installed CBP shape ends at the fork `(31,1,0)`**: the eight checked
`Data.WF.last` certificates, through the elbow rewrite for odd parity. -/
theorem cbp_last_slot (side : Fin 4) (odd b bp : Bool) :
    (((Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).slots b bp).getLast?).map
        Prod.fst =
      some (Tile.Checker.TreeStock.pos 31 1 0) := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.cbpData
  cases odd with
  | false =>
    simp only [Bool.false_eq_true, if_false]
    fin_cases side
    · exact Tile.Construction.Select.Select.BF.data_last b bp
    · exact Tile.Construction.Select.Select.BF1e.data_last b bp
    · exact Tile.Construction.Select.Select.BF2e.data_last b bp
    · exact Tile.Construction.Select.Select.BF3e.data_last b bp
  | true =>
    simp only [if_true]
    change ((Tile.Construction.Passes.Cbp.Elbow.elbowSlots _).getLast?).map Prod.fst = _
    rw [elbow_last_cell]
    fin_cases side
    · exact Tile.Construction.Select.Select.BF0o.data_last b bp
    · exact Tile.Construction.Select.Select.BF1o.data_last b bp
    · exact Tile.Construction.Select.Select.BF2o.data_last b bp
    · exact Tile.Construction.Select.Select.BF3o.data_last b bp

theorem cell_of_last {α : Type} {l : List (Position 3 × α)} {p : Position 3}
    (hl : (l.getLast?).map Prod.fst = some p) (k : Nat) (hk : k + 1 = l.length) :
    (l[k]'(Nat.lt_of_lt_of_eq (Nat.lt_succ_self k) hk)).1 = p := by
  rw [List.getLast?_eq_getElem?] at hl
  have hk' : l.length - 1 = k := by omega
  rw [hk', List.getElem?_eq_getElem (by omega)] at hl
  simpa using hl

theorem cbp_driver_origin (side : Fin 4) (odd : Bool) (n : Nat) :
    (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).driver.origin n =
      Tile.Checker.TreeStock.pos (-32 * (n : Int)) 0 0 := by
  induction n with
  | zero =>
    change (0 : Position 3) = Tile.Checker.TreeStock.pos (-32 * (0 : Int)) 0 0
    funext axis
    fin_cases axis <;> simp [Tile.Checker.TreeStock.pos]
  | succ n ih =>
    change Position.translate (Tile.Construction.Select.Select.pos (-32) 0 0)
      ((Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).driver.origin n) = _
    rw [ih]
    funext axis
    fin_cases axis <;>
      simp [Position.translate, Tile.Checker.TreeStock.pos,
          Tile.Construction.Select.Select.pos] <;> omega

/-- The CBP station origin of column `c < len` is `(32c,0,0)`. -/
theorem cbpStationOrigin_val (side : Fin 4) (odd : Bool) (len c : Nat) (hc : c < len) :
    Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len c =
      Tile.Checker.TreeStock.pos (32 * (c : Int)) 0 0 := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin, cbp_driver_origin]
  funext axis
  fin_cases axis <;> simp [Position.translate, Tile.Checker.TreeStock.pos] <;> omega

/-- The fork of column `c` is the predecessor of the next column's LU. -/
theorem cbp_next_column_cell (side : Fin 4) (odd : Bool) (len c : Nat) (hc : c + 1 < len) :
    Position.translate (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len c)
        (Tile.Checker.TreeStock.pos 31 1 0) =
      Position.translate (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len
          (c + 1))
        (Tile.Checker.TreeStock.pos (-1) 1 0) := by
  rw [cbpStationOrigin_val side odd len c (by omega),
    cbpStationOrigin_val side odd len (c + 1) hc]
  funext axis
  fin_cases axis <;> simp [Position.translate, Tile.Checker.TreeStock.pos] <;> omega

theorem cbpStationOrigin_zero (side : Fin 4) (odd : Bool) (len : Nat) :
    Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len 0 = 0 := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin, Nat.sub_zero]
  funext axis
  simp [Position.translate]

theorem shift_place (f : Tile.Construction.Passes.Out.OutgoingSource.NativeFrame)
    (v u : Position 3) :
    (f.shift v).place u = f.place (v + u) := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.NativeFrame.shift
      Tile.Construction.Passes.Out.OutgoingSource.NativeFrame.place
  rw [QuarterTurn.rotatePosition_add]
  simp only [Position.translate]
  abel

theorem station_position (r : SelectStationRole) :
    r.position = r.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin r.side r.odd r.word.bits.length
          r.column.val)
      ((slotsOf r)[r.slot.val]'r.slot.isLt).1) := by
  dsimp only [SelectStationRole.position, SelectStationRole.localPosition,
    SelectStationRole.station,
        Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.localPosition,
    Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceSlot, slotsOf]

theorem cbp_pred_succ (r : Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole)
    (h : 0 < r.slot.val) :
    r.predecessorPosition =
      (((Tile.Construction.Passes.Out.OutgoingSource.cbpData r.side r.odd).slots r.row.b
          r.row.bp)[r.slot.val - 1]'
        (Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.slot.isLt)).1 := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.predecessorPosition
  rw [dif_neg (by omega)]

theorem cbp_pred_zero (r : Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole)
    (h : r.slot.val = 0) :
    r.predecessorPosition = Tile.Checker.TreeStock.pos (-1) 1 0 := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.predecessorPosition
  rw [dif_pos h]

theorem station_pred_succ (r : SelectStationRole) (h : 0 < r.slot.val) :
    r.predecessorPosition = r.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin r.side r.odd r.word.bits.length
          r.column.val)
      ((slotsOf r)[r.slot.val - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.slot.isLt)).1) := by
  show r.frame.place (Position.translate _ r.station.predecessorPosition) = _
  rw [cbp_pred_succ r.station h]
  rfl

theorem station_pred_zero (r : SelectStationRole) (h : r.slot.val = 0) :
    r.predecessorPosition = r.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin r.side r.odd r.word.bits.length
          r.column.val)
      (Tile.Checker.TreeStock.pos (-1) 1 0)) := by
  show r.frame.place (Position.translate _ r.station.predecessorPosition) = _
  rw [cbp_pred_zero r.station h]

theorem sourcePrefix_cell (r : SelectStationRole) (k : Nat) (hk : k ≤ r.slot.val) :
    (r.sourcePrefix[k]?).map Prod.fst = some (r.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin r.side r.odd r.word.bits.length
          r.column.val)
      ((slotsOf r)[k]'(Nat.lt_of_le_of_lt hk r.slot.isLt)).1)) := by
  have hlt : k < (slotsOf r).length := Nat.lt_of_le_of_lt hk r.slot.isLt
  unfold SelectStationRole.sourcePrefix
  simp only
  rw [List.getElem?_map, List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hlt]
  rfl

/-- PC along a serial SELECT station edge. -/
theorem select_serial_predCell (before after : SelectStationRole)
    (word : before.word = after.word) (side : before.side = after.side)
    (odd : before.odd = after.odd) (frame : before.frame = after.frame)
    (column : before.column.val = after.column.val) (row : before.trace.row = after.trace.row)
    (next : after.slot.val = before.slot.val + 1) :
    before.position = after.predecessorPosition := by
  rw [station_position, station_pred_succ after (by omega), column, frame]
  have hl : slotsOf before = slotsOf after := by
    simp only [slotsOf]; rw [row, side, odd]
  have hget := get_congr_list hl before.slot
    ⟨after.slot.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) after.slot.isLt⟩ (by simp only; omega)
  have hw : before.word.bits.length = after.word.bits.length := by rw [word]
  have e1 : Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin before.side before.odd
      before.word.bits.length =
      Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin after.side after.odd
          after.word.bits.length := by
    rw [side, odd, hw]
  have e2 := congrArg Prod.fst hget
  simp only [List.get_eq_getElem] at e2
  exact congrArg₂ (fun o x => after.frame.place (Position.translate (o after.column.val) x)) e1 e2

/-- PC along a pending SELECT refinement. -/
theorem select_pending_predCell (before after : SelectStationRole)
    (refinement : before.PendingRefinement after)
    (next : after.slot.val = before.slot.val + 1) :
    before.position = after.predecessorPosition := by
  obtain ⟨word, side, odd, frame, column, -, -, -, hprefix⟩ := refinement
  have h1 := sourcePrefix_cell before before.slot.val le_rfl
  have h2 := sourcePrefix_cell after before.slot.val (by omega)
  rw [hprefix, List.getElem?_take_of_lt (by omega), h2] at h1
  rw [station_position, station_pred_succ after (by omega)]
  have hidx : after.slot.val - 1 = before.slot.val := by omega
  simp only [hidx]
  exact (Option.some.inj h1).symm

/-- PC along a SELECT next-column edge. -/
theorem select_nextColumn_predCell (before after : SelectStationRole)
    (word : before.word = after.word) (side : before.side = after.side)
    (odd : before.odd = after.odd) (frame : before.frame = after.frame)
    (last : before.slot.val + 1 = (slotsOf before).length)
    (first : after.slot.val = 0) (column : after.column.val = before.column.val + 1) :
    before.position = after.predecessorPosition := by
  rw [station_position, station_pred_zero after first,
    cell_of_last (cbp_last_slot before.side before.odd _ _) before.slot.val last, frame]
  have hw : before.word.bits.length = after.word.bits.length := by rw [word]
  have hlen : before.column.val + 1 < before.word.bits.length := by
    have := after.column.isLt
    omega
  have e1 : Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin before.side before.odd
      before.word.bits.length =
      Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin after.side after.odd
          after.word.bits.length := by
    rw [side, odd, hw]
  rw [cbp_next_column_cell before.side before.odd _ _ hlen, e1, column]

/-- PC along the SELECT station → extra fork. -/
theorem select_reset_predCell (before : SelectStationRole) (after : SelectReturnRole)
    (edge : SelectStationToReturn before after) :
    before.position = after.predecessorPosition := by
  obtain ⟨word, side, odd, frame, column, -, -, -, last, extra, index⟩ := edge
  rw [station_position, cell_of_last (cbp_last_slot before.side before.odd _ _) before.slot.val
      last]
  have hp : after.predecessorPosition = after.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin after.word.bits.length
          (after.word.bits.length - 1))
      (Tile.Checker.TreeStock.pos 31 1 0)) := by
    unfold SelectReturnRole.predecessorPosition SelectReturnRole.predecessorLocal
    rw [dif_pos index, if_pos extra]
  rw [hp, frame, Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq]
  have hw : before.word.bits.length = after.word.bits.length := by rw [word]
  have hc : before.column.val = after.word.bits.length - 1 := by
    rw [column]; have := after.exit.final; omega
  rw [hc, hw]

/-- The moves of a SELECT return role depend only on its exit row, column, key and extra flag. -/
theorem return_moves_eq (a b : SelectReturnRole) (word : a.word = b.word)
    (side : a.side = b.side) (odd : a.odd = b.odd)
    (column : a.exit.column.val = b.exit.column.val) (row : a.exit.trace.row = b.exit.trace.row)
    (key : a.exit.key = b.exit.key) (extra : a.extra = b.extra) : a.moves = b.moves := by
  unfold SelectReturnRole.moves
      Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.extraMoves
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.returnMoves
  rw [extra, column, row, key]
  have hw : a.word.bits.length = b.word.bits.length := by rw [word]
  rw [hw, side, odd]

/-- The return head piece ends at `(0,18,0)`. -/
theorem headPiece_last :
    (Tile.Construction.Passes.Out.BtermLiftJ.headPiece.getLast?).map Prod.fst =
        some ((0, 18, 0) : Tile.Construction.Passes.Out.BtermLiftJ.Pt) := by
  rfl

theorem bodyM_last (m : Nat) :
    ((Tile.Construction.Passes.Out.BtermLiftJ.bodyM m).getLast?).map Prod.fst =
      some (Tile.Checker.TreeStock.pos (-1) 18 0) := by
  have hne : Tile.Construction.Passes.Out.BtermLiftJ.headPiece ≠ [] := by
    intro h
    have := headPiece_last
    rw [h] at this
    cases this
  unfold Tile.Construction.Passes.Out.BtermLiftJ.bodyM
  rw [List.getLast?_append_of_ne_nil _ (by simp [hne]),
    List.getLast?_append_of_ne_nil _ (by simp [hne]),
    List.getLast?_append_of_ne_nil _ (by simp [hne]), List.getLast?_map]
  revert hne
  generalize hp : Tile.Construction.Passes.Out.BtermLiftJ.headPiece.getLast? = o
  intro _
  have := headPiece_last
  rw [hp] at this
  cases o with
  | none => cases this
  | some x =>
    simp only [Option.map_some, Option.some.injEq] at this ⊢
    simp only [Tile.Construction.Passes.Out.BtermLiftJ.toMove,
        Tile.Construction.Passes.Out.BtermLiftJ.P, Tile.Construction.Passes.Out.BtermLiftJ.sh, this]
    funext axis
    fin_cases axis <;> simp [Tile.Checker.TreeStock.pos]

theorem return_position (r : SelectReturnRole) :
    r.position = r.frame.place ((r.moves[r.index.val]'r.index.isLt).1) := rfl

theorem getElem_congr_list {α : Type} {l l' : List α} (h : l = l') {i j : Nat} (hij : i = j)
    (hi : i < l.length) (hj : j < l'.length) : l[i] = l'[j] := by
  subst h
  subst hij
  rfl

/-- PC along a SELECT return edge. -/
theorem select_return_predCell (before after : SelectReturnRole)
    (edge : SelectReturnEdge before after) :
    before.position = after.predecessorPosition := by
  obtain ⟨word, side, odd, frame, column, row, key, -, -, step⟩ := edge
  simp only [SelectReturnRole.predecessorPosition, SelectReturnRole.predecessorLocal]
  rcases step with ⟨extra, next⟩ | ⟨bextra, aextra, blast, first⟩
  · rw [dif_neg (by omega), return_position, frame, List.get_eq_getElem]
    have hm := return_moves_eq before after word side odd column row key extra
    exact congrArg (fun x => after.frame.place x.1)
      (getElem_congr_list hm (i := before.index.val) (j := after.index.val - 1) (by omega) _ _)
  · rw [dif_pos first, if_neg (by simp [aextra]), return_position, frame]
    have hm : before.moves = before.exit.extraMoves := by
      unfold SelectReturnRole.moves; exact if_pos bextra
    have hl : before.exit.extraMoves.length = 1 := by
      simp [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.extraMoves]
    have hi : before.index.val = 0 := by
      have := blast.trans (congrArg List.length hm)
      omega
    refine (congrArg (fun x => after.frame.place x.1)
      (getElem_congr_list hm hi before.index.isLt (by omega))).trans ?_
    simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.extraMoves,
        List.getElem_cons_zero,
      Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq]
    have hw : before.word.bits.length = after.word.bits.length := by rw [word]
    have hc : before.exit.column.val = after.word.bits.length - 1 := by
      rw [column]; have := after.exit.final; omega
    rw [hc, hw]

/-- PC along the SELECT return → dispatch seam. -/
theorem select_dispatch_predCell (before : SelectReturnRole)
    (after : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence)
    (root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root)
        (phase : Fin (root.content.n + 1))
    (column : Fin (root.phaseWord phase.val).bits.length)
    (trace : Tile.Construction.Passes.Out.OutgoingSource.CbpColumn root.side
        (root.phaseParity phase.val)
      (root.phaseStart phase.val) (root.phaseWord phase.val).bits column)
    (piece : after.source = .cbpStation root phase column trace) (body : before.extra = false)
    (last : before.index.val + 1 = before.moves.length) (frame : root.frame = before.frame)
    (phaseZero : phase.val = 0) (columnZero : column.val = 0) (first : after.index.val = 0) :
    before.position = after.predecessorPosition := by
  have hm : before.moves = before.exit.returnMoves := by
    unfold SelectReturnRole.moves; exact if_neg (by simp [body])
  have hlast : (before.exit.returnMoves.getLast?).map Prod.fst =
      some (Tile.Checker.TreeStock.pos (-1) 18 0) := by
    unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.returnMoves
    rw [List.getLast?_map, ← bodyM_last (before.word.bits.length - 1)]
    cases (Tile.Construction.Passes.Out.BtermLiftJ.bodyM
        (before.word.bits.length - 1)).getLast? <;> rfl
  have last' := last.trans (congrArg List.length hm)
  rw [return_position]
  have e := getElem_congr_list hm (i := before.index.val) (j := before.index.val) rfl
    before.index.isLt (by omega)
  refine (congrArg (fun x => before.frame.place x.1) e).trans ?_
  refine (congrArg before.frame.place (cell_of_last hlast before.index.val last')).trans ?_
  simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.predecessorPosition,
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.predecessorLocal,
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.frame]
  rw [dif_pos first, piece]
  simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourcePiece.producer,
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourcePiece.frame,
        Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.phaseFrame]
  rw [columnZero, cbpStationOrigin_zero, phaseZero, shift_place, frame]
  congr 1
  funext axis
  fin_cases axis <;> simp [Position.translate, Tile.Checker.TreeStock.pos]

/-- **Lemma PC** (paper §1.2): along every native source edge, the parent's source cell is
the child's predecessor cell.  Only the two cross-family seams are hypotheses. -/
theorem edge_predCell (hcd : CdSelectSeam code hcode hseed) (htdn : TdnGateSeam code)
    {ref : Tile.Construction.Passes.Out.OutgoingSource.EntryRef}
        {s₀ s : AuthSource code hcode hseed}
    (h : AuthSourceEdge ref s₀ s) : s₀.move.1 = s.predCell := by
  cases h with
  | receiver context before after edge => exact receiver_edge_predCell edge
  | receiverSelect context index after last word side parity frame column first =>
    show ((context.cdMoves hcode hseed).get index).1 = after.predecessorPosition
    rw [hcd context index last, station_pred_zero after first, frame, column,
      cbpStationOrigin_zero]
    congr 1
    funext axis
    simp [Position.translate]
  | selectStation before after oldChoice newChoice edge choice =>
    show before.position = after.predecessorPosition
    cases edge with
    | serial word side odd frame column row control written next =>
      exact select_serial_predCell before after word side odd frame column row next
    | pending refinement next => exact select_pending_predCell before after refinement next
    | nextColumn word side odd frame last first column control written =>
      exact select_nextColumn_predCell before after word side odd frame last first column
  | selectReset before after choice edge => exact select_reset_predCell before after edge
  | selectReturn before after choice edge => exact select_return_predCell before after edge
  | selectDispatch before choice after root phase column trace piece body last word sender job
      version anchor side parity frame phaseZero columnZero first pending =>
    exact select_dispatch_predCell before after root phase column trace piece body last frame
      phaseZero columnZero first
  | dispatch before after edge => exact edge.position
  | dispatchOutgoing before after edge => exact edge.position
  | outgoing before after edge => exact edge.position
  | outgoingReceiver before context column index target last gate firstColumn first =>
    show before.position = receiverPred (hcode := hcode) (hseed := hseed) context (.q6 column index)
    rw [receiverPred, dif_neg (by omega), dif_neg (by omega)]
    exact htdn before context target last

/-- **PC at the seed entry**: an `Initial` source is a receiver source whose predecessor
cell is its context's gate cell. -/
theorem initial_predCell {par self : Tile.Construction.Passes.Out.OutgoingSource.EntryRef}
    {s : AuthSource code hcode hseed} (h : s.Initial par self) :
    ∃ (context : ReceiverContext code) (role : ReceiverRole hcode hseed context),
      s = .receiver context role ∧ s.predCell = context.gatePosition := by
  cases s with
  | receiver context role =>
    cases role with
    | q6 c i =>
      obtain ⟨_, _, _, _, _, _, _, _, hc, hi⟩ := h
      refine ⟨context, .q6 c i, rfl, ?_⟩
      show receiverPred (hcode := hcode) (hseed := hseed) context (.q6 c i) = _
      rw [receiverPred, dif_neg (by omega), dif_neg (by omega)]
    | _ => exact False.elim h
  | _ => exact False.elim h

end

end Tile.Construction.Tower.PredCell



end

-- source: Tile.Construction.Tower.BirthChain
section

set_option autoImplicit false

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
  Tile.Construction.Platform.Construction.codeData

namespace Tile.Construction.Tower.BirthChain

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Prefix.Source Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- A prior binding at `p` moves to a later occurrence `c` whose prior family extends `p`'s. -/
theorem selectedRootBindingPrior_mono {p c : history.NonseedOccurrence}
    {prev' : Prior history p} {prev : Prior history c}
    (hp : history.rank p < history.rank c)
    (hagree : ∀ c' (h : history.rank c' < history.rank p), prev' c' h = prev c' (lt_trans h hp))
    {root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root}
    (h : SelectedRootBindingPrior prev' root) : SelectedRootBindingPrior prev root := by
  obtain ⟨selected, terminal, role, final, lastChoice, hs, ht, hsel, hrs, hrt, rest⟩ := h
  refine ⟨selected, terminal, role, final, lastChoice, lt_trans hs hp, lt_trans ht hp, hsel,
    ?_, ?_, rest⟩
  · rw [← hagree selected hs]; exact hrs
  · rw [← hagree terminal ht]; exact hrt

end Tile.Construction.Tower.BirthChain



end

-- source: Tile.Construction.Passes.Cbp.StationLinks
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.StationLinks

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select

open Tile.Construction.Intake.DeliveryLinks

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin)

/-- The last slot of a checked route passes the exit check. -/
theorem routeB_last (D : Data) (b bp final : Bool) :
    ∀ (l : List Slot) (occ : List (Position 3)), D.routeB b bp final occ l = true →
      ∀ last, l.getLast? = some last →
        (if final then D.exitHeadB last.2.1 else D.exitLUB last.2.1) = true
  | [], _, h, _, _ => by simp [Data.routeB] at h
  | [x], _, h, last, hl => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst hl
    simp only [Data.routeB, Bool.and_eq_true] at h
    exact h.1.2
  | x :: y :: rest, occ, h, last, hl => by
    simp only [Data.routeB, Bool.and_eq_true] at h
    exact routeB_last D b bp final (y :: rest) (x.1 :: occ) h.2 last
      (by rwa [List.getLast?_cons_cons] at hl)

theorem wf_exits {D : Data} (hW : D.WF) (b bp : Bool) :
    ∃ x, (D.slots b bp).getLast? = some x ∧ x.1 = pos 31 1 0 ∧
      D.exitLUB x.2.1 = true ∧ D.exitHeadB x.2.1 = true := by
  have hl := hW.last b bp
  cases hx : (D.slots b bp).getLast? with
  | none => rw [hx] at hl; exact absurd hl (by simp)
  | some x =>
    rw [hx] at hl
    refine ⟨x, rfl, Option.some.inj hl, ?_, ?_⟩
    · simpa using routeB_last D b bp false _ _ (hW.routes b bp false) x hx
    · simpa using routeB_last D b bp true _ _ (hW.routes b bp true) x hx

theorem even_wf (side : Fin 4) : (Tile.Construction.Family.Select.evenData side).WF := by
  fin_cases side
  · exact BF.data_wf
  · exact BF1e.data_wf
  · exact BF2e.data_wf
  · exact BF3e.data_wf

end Tile.Construction.Passes.Cbp.StationLinks



end

-- source: Tile.Construction.Tower.PredSeams
section

set_option autoImplicit false

namespace Tile.Construction.Tower.PredSeams

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Checker.TreeStock (pos)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem getElem_of_getLast? {α : Type} (l : List α) (i : Nat) (hi : i < l.length)
    (hlast : i + 1 = l.length) {m : α} (h : l.getLast? = some m) : l[i] = m := by
  rw [List.getLast?_eq_getElem?] at h
  have e : l.length - 1 = i := by omega
  rw [e, List.getElem?_eq_getElem hi] at h
  exact Option.some.inj h

theorem getLast?_append_of {α : Type} (l l' : List α) {m : α} (h : l'.getLast? = some m) :
    (l ++ l').getLast? = some m := by
  rw [List.getLast?_append, h]
  rfl

/-- **LanePlace.** The context's first frame places every point at its lane cell. -/
theorem firstFrame_place (c : ReceiverContext code) (v : Position 3) :
    c.firstFrame.place v = c.place v := by
  have h := Tile.Construction.Family.FamNativeIntake.laneCell_translate code.tiles.length
    (Tile.Construction.Model.ServiceInstallLayout.incoming c.receiver c.side) v 0
  have hv : Position.translate v (0 : Position 3) = v := by
    simp [Position.translate]
  rw [hv] at h
  show Position.translate (c.place 0) (QuarterTurn.rotatePosition
      (Tile.Construction.Native.QT.rhoPow c.turn.val) v) =
    Tile.Construction.Intake.Lane.laneCell code.tiles.length
        (Tile.Construction.Model.ServiceInstallLayout.incoming c.receiver c.side) v
  rw [h]
  unfold Tile.Construction.Family.FamNativeIntake.laneRot
  simp only [Position.translate]
  exact add_comm _ _

theorem frame_shift_place (f : NativeFrame) (a b : Position 3) :
    (f.shift a).place b = f.place (a + b) := by
  simp only [NativeFrame.shift, NativeFrame.place, Position.translate,
    QuarterTurn.rotatePosition_add]
  abel

/-- The last move of a TDN route is its gate at local `(-1,18,-7)`. -/
theorem tdnRoute_last (w : WordVersion) (pass : Fin 12) (p : Bool) (j : Fin 4) :
    ∃ t, ((SourcePiece.tdnRoute w pass p).moves j).getLast? = some (pos (-1) 18 (-7), t) := by
  obtain ⟨en, hen, hc, -⟩ := Tile.Construction.Passes.Tdn.RouteJ.gate_ent
  refine ⟨plainTile j ((GlueLift.liftTile (Tile.Construction.Passes.Tdn.RouteJ.spellT pass p))
      en.t), ?_⟩
  simp only [SourcePiece.moves, Tile.Construction.Passes.Tdn.RouteJ.routeBody, List.getLast?_map]
  rw [getLast?_append_of _ _ (getLast?_append_of _ _ (by rw [List.getLast?_map, hen]; rfl))]
  simp only [Option.map_some, Tile.Construction.Passes.Tdn.RouteJ.mvS, hc,
      Tile.Construction.Passes.Tdn.RouteJ.sh32_zero, add_zero]
  rfl

/-- **TdnGateSeam** (static, proved). -/
theorem tdnGateSeam : Tile.Construction.Tower.PredCell.TdnGateSeam code := by
  intro before context htarget hlast
  obtain ⟨w, pass, p, hpiece, hframe⟩ := handoff_q6_frame htarget
  have hloc : before.localMove.1 = pos (-1) 18 (-7) := by
    obtain ⟨t, ht⟩ : ∃ t, (before.source.moves before.frame.turn).getLast? =
        some (pos (-1) 18 (-7), t) := by
      rw [hpiece]; exact tdnRoute_last w pass p before.frame.turn
    unfold Occurrence.localMove
    rw [getElem_of_getLast? _ _ before.index.isLt hlast ht]
  show before.frame.place before.localMove.1 = context.place (pos (-1) 1 0)
  rw [hloc, ← firstFrame_place, hframe, frame_shift_place]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The C′/D′ frame is affine with linear part the SELECT frame's quarter turn. -/
theorem cdPlace_eq_select (context : ReceiverContext code) (v : Position 3) :
    context.cdPlace hcode hseed v = (context.selectFrame hcode hseed).place v := by
  have hlin := (context.retFrame hcode hseed).lin v (Tile.Construction.Return.CdNativeJ.cdOff
      context.cdWidth)
  have h0 : context.cdPlace hcode hseed 0 =
      (context.retFrame hcode hseed).ρ (Tile.Construction.Return.CdNativeJ.cdOff
          context.cdWidth) := by
    unfold ReceiverContext.cdPlace
    congr 1
    simp [Position.translate]
  have hcomm : Position.translate (Tile.Construction.Return.CdNativeJ.cdOff context.cdWidth) v =
      Position.translate v (Tile.Construction.Return.CdNativeJ.cdOff context.cdWidth) := by
    simp only [Position.translate]; exact add_comm _ _
  show (context.retFrame hcode hseed).ρ
      (Position.translate (Tile.Construction.Return.CdNativeJ.cdOff context.cdWidth) v) =
    Position.translate (context.cdPlace hcode hseed 0)
      (QuarterTurn.rotatePosition (Tile.Construction.Native.QT.rhoPow (2 + context.side).val) v)
  rw [hcomm, hlin, h0, Position.translate, Position.translate]
  rw [add_comm]
  congr 1
  show Tile.Construction.Return.RetNativeJ.rotP 2 context.side v = _
  unfold Tile.Construction.Return.RetNativeJ.rotP
  generalize context.side = s
  fin_cases s <;> funext i <;> fin_cases i <;>
    simp [Tile.Construction.Native.QT.rhoPow, Tile.Construction.Native.QT.rho,
        Tile.Construction.Native.QT.comp, QuarterTurn.rotatePosition] <;> ring

/-- The last CD move is the B_GATE at `cdPlace (-1,1,0)`. -/
theorem cdMoves_last (context : ReceiverContext code) :
    ∃ t, (context.cdMoves hcode hseed).getLast? =
      some (context.cdPlace hcode hseed (pos (-1) 1 0), t) := by
  unfold ReceiverContext.cdMoves
  simp only [Tile.Construction.Return.CdNativeJ.cdFullJ, List.map_append, List.map_cons,
      List.map_nil]
  refine ⟨_, getLast?_append_of _ _ rfl⟩

/-- **CdSelectSeam** (static, proved). -/
theorem cdSelectSeam : Tile.Construction.Tower.PredCell.CdSelectSeam code hcode hseed := by
  intro context index hlast
  obtain ⟨t, ht⟩ := cdMoves_last (hcode := hcode) (hseed := hseed) context
  have h := getElem_of_getLast? _ _ index.isLt hlast ht
  rw [List.get_eq_getElem, h, ← cdPlace_eq_select]

/-- **Lemma PC with no premise.** -/
theorem edge_predCell' {ref : Tile.Construction.Passes.Out.OutgoingSource.EntryRef}
    {s₀ s : AuthSource code hcode hseed}
    (h : AuthSourceEdge ref s₀ s) : s₀.move.1 = s.predCell :=
  Tile.Construction.Tower.PredCell.edge_predCell cdSelectSeam tdnGateSeam h

end

end Tile.Construction.Tower.PredSeams



end

-- source: Tile.Construction.Tower.BlockedOccupied
section

set_option autoImplicit false

namespace Tile.Construction.Tower.BlockedOccupied

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.PredCell

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem mem_take_map {α β : Type} {l : List α} {g : α → β} {i : Nat} {q : β}
    (h : q ∈ (l.take i).map g) : ∃ (k : Nat) (hk : k < l.length), k < i ∧ g l[k] = q := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
  obtain ⟨k, hk, rfl⟩ := List.mem_take_iff_getElem.mp ha
  exact ⟨k, by omega, by omega, rfl⟩

theorem take_map_mem {α β : Type} {l : List α} {g : α → β} {i k : Nat} (hk : k < l.length)
    (hki : k < i) : g l[k] ∈ (l.take i).map g :=
  List.mem_map.mpr ⟨l[k], List.mem_take_iff_getElem.mpr ⟨k, by omega, rfl⟩, rfl⟩

/-- One step of a prefix: a cell of the first `i+1` entries is among the first `i` or is
entry `i`. -/
theorem prefix_step {α β : Type} {l : List α} {g : α → β} {i : Nat} (hi : i < l.length) {q : β}
    (h : q ∈ (l.take (i+1)).map g) : q ∈ (l.take i).map g ∨ q = g l[i] := by
  obtain ⟨k, hk, hki, rfl⟩ := mem_take_map h
  rcases Nat.lt_or_ge k i with hlt | hge
  · exact Or.inl (take_map_mem hk hlt)
  · have : k = i := by omega
    subst this
    exact Or.inr rfl

theorem take_zero_map {α β : Type} {l : List α} {g : α → β} {q : β}
    (h : q ∈ (l.take 0).map g) : False := by
  simp at h

theorem cellsBefore_step {l : List StringMove} {i j : Nat} (hi : i < l.length) (hj : j = i + 1)
    {q : Position 3} (h : q ∈ cellsBefore l j) : q ∈ cellsBefore l i ∨ q = l[i].1 := by
  subst hj
  exact prefix_step hi h

theorem cellsBefore_zero {l : List StringMove} {j : Nat} (hj : j = 0) {q : Position 3}
    (h : q ∈ cellsBefore l j) : False := by
  subst hj
  exact take_zero_map h

theorem mem_q6_earlier (context : ReceiverContext code) (c : Fin context.original.bits.length)
    {q : Position 3}
    (h : q ∈ ((List.finRange context.original.bits.length).filter
      (fun d => decide (d.val < c.val))).flatMap (fun d => (context.q6Moves d).map Prod.fst)) :
    ∃ d : Fin context.original.bits.length, d.val < c.val ∧ q ∈
        (context.q6Moves d).map Prod.fst := by
  obtain ⟨d, hd, hq⟩ := List.mem_flatMap.mp h
  refine ⟨d, ?_, hq⟩
  have := (List.mem_filter.mp hd).2
  simpa using this

theorem q6_earlier_mem (context : ReceiverContext code) (c d : Fin context.original.bits.length)
    (hd : d.val < c.val) {q : Position 3} (hq : q ∈ (context.q6Moves d).map Prod.fst) :
    q ∈ ((List.finRange context.original.bits.length).filter
      (fun d => decide (d.val < c.val))).flatMap (fun d => (context.q6Moves d).map Prod.fst) :=
  List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr ⟨List.mem_finRange d, by simpa using hd⟩, hq⟩

theorem mem_apex_earlier (context : ReceiverContext code) (j : Nat) {q : Position 3}
    (h : q ∈ ((List.finRange 55).filter (fun k => decide (k.val < j))).map
      (fun k => (context.apexMove hcode hseed k).1)) :
    ∃ k : Fin 55, k.val < j ∧ (context.apexMove hcode hseed k).1 = q := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
  exact ⟨k, by simpa using (List.mem_filter.mp hk).2, rfl⟩

theorem apex_earlier_mem (context : ReceiverContext code) (j : Nat) (k : Fin 55) (hk : k.val < j) :
    (context.apexMove hcode hseed k).1 ∈ ((List.finRange 55).filter
        (fun k => decide (k.val < j))).map
      (fun k => (context.apexMove hcode hseed k).1) :=
  List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨List.mem_finRange k, by simpa using hk⟩, rfl⟩

/-- **Prior step along a receiver edge.** -/
theorem receiver_prior_step {context : ReceiverContext code}
    {before after : ReceiverRole hcode hseed context} (h : ReceiverEdge before after)
    {q : Position 3} (hq : q ∈ receiverPrior context after) :
    q ∈ receiverPrior context before ∨ q = before.move.1 := by
  cases h with
  | q6 c i j next =>
    simp only [receiverPrior] at hq ⊢
    rcases List.mem_append.mp hq with hq | hq
    · exact Or.inl (List.mem_append_left _ hq)
    · rcases cellsBefore_step i.isLt next hq with hq | hq
      · exact Or.inl (List.mem_append_right _ hq)
      · exact Or.inr hq
  | q6Column c d i j column last first =>
    simp only [receiverPrior] at hq ⊢
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨e, he, hqe⟩ := mem_q6_earlier context d hq
      rcases Nat.lt_or_ge e.val c.val with hlt | hge
      · exact Or.inl (List.mem_append_left _ (q6_earlier_mem context c e hlt hqe))
      · obtain rfl : e = c := Fin.ext (by omega)
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hqe
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
        rcases Nat.lt_or_ge k i.val with hki | hki
        · exact Or.inl (List.mem_append_right _ (take_map_mem hk hki))
        · have : k = i.val := by omega
          subst this
          exact Or.inr rfl
    · exact (cellsBefore_zero first hq).elim
  | q6Chain c i j column last first => exact (cellsBefore_zero first hq).elim
  | chain i j next => exact cellsBefore_step i.isLt next hq
  | chainProbe i row j last zero first => exact (cellsBefore_zero first hq).elim
  | probe row i j next => exact cellsBefore_step i.isLt next hq
  | probeReset row reset i j same last first => exact (cellsBefore_zero first hq).elim
  | reset row i j next => exact cellsBefore_step i.isLt next hq
  | resetProbe reset row i j next last first => exact (cellsBefore_zero first hq).elim
  | probeApex row i apex terminal last first =>
    simp only [receiverPrior] at hq
    obtain ⟨k, hk, -⟩ := mem_apex_earlier context apex.val hq
    omega
  | apex i j next =>
    simp only [receiverPrior] at hq ⊢
    obtain ⟨k, hk, rfl⟩ := mem_apex_earlier context j.val hq
    rcases Nat.lt_or_ge k.val i.val with hki | hki
    · exact Or.inl (apex_earlier_mem context i.val k hki)
    · obtain rfl : k = i := Fin.ext (by omega)
      exact Or.inr rfl
  | claim i tip =>
    simp only [receiverPrior] at hq ⊢
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hq
    rcases Nat.lt_or_ge k.val i.val with hki | hki
    · exact Or.inl (apex_earlier_mem context i.val k hki)
    · obtain rfl : k = i := Fin.ext (by have := k.isLt; omega)
      exact Or.inr rfl
  | claimRet i first => exact (cellsBefore_zero first hq).elim
  | ret i j next => exact cellsBefore_step i.isLt next hq
  | retCd i j last first => exact (cellsBefore_zero first hq).elim
  | cd i j next => exact cellsBefore_step i.isLt next hq

theorem station_prior (r : SelectStationRole) :
    (r.sourcePrefix.take r.slot.val).map Prod.fst =
      selPre r.side r.odd r.frame r.word.bits.length r.column.val r.trace.row r.slot.val := by
  unfold SelectStationRole.sourcePrefix selPre
  rw [← List.map_take, List.take_take, Nat.min_eq_left (Nat.le_succ _), List.map_map]
  rfl

theorem station_full (r : SelectStationRole) :
    r.sourcePrefix.map Prod.fst =
      selPre r.side r.odd r.frame r.word.bits.length r.column.val r.trace.row (r.slot.val+1) := by
  unfold SelectStationRole.sourcePrefix selPre
  rw [List.map_map]
  rfl

theorem station_position (r : SelectStationRole) :
    r.position = r.frame.place (Position.translate
      (cbpStationOrigin r.side r.odd r.word.bits.length r.column.val)
      (((cbpData r.side r.odd).slots r.trace.row.b r.trace.row.bp)[r.slot.val]'r.slot.isLt).1) := by
  simp only [SelectStationRole.position, SelectStationRole.localPosition, SelectStationRole.station,
    CbpStationRole.localPosition, CbpStationRole.sourceSlot]

/-- The SELECT prior step at `slot+1` of the same parameters. -/
theorem selPre_step (r : SelectStationRole) {q : Position 3}
    (h : q ∈ selPre r.side r.odd r.frame r.word.bits.length r.column.val r.trace.row
      (r.slot.val+1)) :
    q ∈ (r.sourcePrefix.take r.slot.val).map Prod.fst ∨ q = r.position := by
  rw [station_prior]
  unfold selPre at h ⊢
  rcases prefix_step r.slot.isLt h with h | h
  · exact Or.inl h
  · exact Or.inr (h.trans (station_position r).symm)

/-- `selPre_step` with the parameters given by equalities (no dependent rewriting). -/
theorem selPre_step' (r : SelectStationRole) {side : Fin 4} {odd : Bool} {frame : NativeFrame}
    {len col : Nat} {row : Tile.Construction.Select.Select.Row}
    (hs : r.side = side) (ho : r.odd = odd) (hf : r.frame = frame)
    (hl : r.word.bits.length = len) (hc : r.column.val = col) (hr : r.trace.row = row)
    {q : Position 3} (h : q ∈ selPre side odd frame len col row (r.slot.val+1)) :
    q ∈ (r.sourcePrefix.take r.slot.val).map Prod.fst ∨ q = r.position := by
  subst hs ho hf hl hc hr
  exact selPre_step r h

theorem moves_cells (r : SelectReturnRole) :
    r.moves.map Prod.fst = retCells r.side r.odd r.word.bits.length r.exit.column.val r.extra := by
  unfold SelectReturnRole.moves retCells
  split_ifs
  · simp [Dispatch.CbpExit.extraMoves]
  · simp [Dispatch.CbpExit.returnMoves, List.map_map, Function.comp_def]

theorem extra_place (r : SelectReturnRole) :
    (r.exit.extraMoves.map fun m => r.frame.place m.1) =
      [r.frame.place (Position.translate
        (cbpStationOrigin r.side r.odd r.word.bits.length r.exit.column.val)
        (Tile.Checker.TreeStock.pos 31 2 0))] := by
  simp only [Dispatch.CbpExit.extraMoves, List.map_cons, List.map_nil]

theorem moves_place (r : SelectReturnRole) (k : Nat) :
    ((r.moves.take k).map fun m => r.frame.place m.1) =
      ((retCells r.side r.odd r.word.bits.length r.exit.column.val r.extra).take k).map
        r.frame.place := by
  rw [← moves_cells, ← List.map_take, List.map_map]
  rfl

/-- The prior cells of a return role in parameter form. -/
theorem return_prior (r : SelectReturnRole) (choice : EntryRef) :
    (AuthSource.selectReturn (code := code) (hcode := hcode) (hseed := hseed) r choice).prior =
      retPrior r.side r.odd r.frame r.word.bits.length r.exit.column.val r.extra r.index.val := by
  show (if r.extra then [] else r.exit.extraMoves.map fun m => r.frame.place m.1) ++
      ((r.moves.take r.index.val).map fun m => r.frame.place m.1) = _
  rw [extra_place, moves_place]
  rfl

theorem getElem_of_map_eq {α β : Type} {l : List (α × β)} {c : List α} (e : l.map Prod.fst = c)
    (i : Nat) (hi : i < c.length) (hl : i < l.length) :
    c.get ⟨i, hi⟩ = (l.get ⟨i, hl⟩).1 := by
  subst e
  simp

theorem retCells_length (r : SelectReturnRole) :
    r.index.val < (retCells r.side r.odd r.word.bits.length r.exit.column.val r.extra).length := by
  rw [← moves_cells, List.length_map]
  exact r.index.isLt

theorem return_position' (r : SelectReturnRole) :
    r.position = r.frame.place
      ((retCells r.side r.odd r.word.bits.length r.exit.column.val r.extra)[r.index.val]'
        (retCells_length r)) := by
  have h := getElem_of_map_eq (moves_cells r) r.index.val (retCells_length r) r.index.isLt
  rw [List.get_eq_getElem] at h
  rw [h]
  rfl

theorem getElem_singleton_of {α : Type} {l : List α} {x : α} (hl : l = [x]) (i : Nat)
    (hi : i < l.length) : l[i] = x := by
  subst hl
  simp

/-- **The return prior step**, with parameters given by equalities. -/
theorem ret_prior_step (r : SelectReturnRole) {side : Fin 4} {odd : Bool} {frame : NativeFrame}
    {len col : Nat} (hs : r.side = side) (ho : r.odd = odd) (hf : r.frame = frame)
    (hl : r.word.bits.length = len) (hc : r.exit.column.val = col) {extra : Bool} {k : Nat}
    (hstep : (r.extra = extra ∧ k = r.index.val+1) ∨
      (r.extra = true ∧ extra = false ∧ r.index.val+1 = r.moves.length ∧ k = 0))
    {q : Position 3} (h : q ∈ retPrior side odd frame len col extra k) :
    q ∈ retPrior r.side r.odd r.frame r.word.bits.length r.exit.column.val r.extra r.index.val ∨
      q = r.position := by
  subst hs ho hf hl hc
  rcases hstep with ⟨hx, hk⟩ | ⟨hb, hx, -, hk⟩
  · subst hx hk
    unfold retPrior at h ⊢
    rcases List.mem_append.mp h with h | h
    · exact Or.inl (List.mem_append_left _ h)
    · rcases prefix_step (retCells_length r) h with h | h
      · exact Or.inl (List.mem_append_right _ h)
      · exact Or.inr (h.trans (return_position' r).symm)
  · subst hx hk
    right
    simp only [retPrior, Bool.false_eq_true, ↓reduceIte, List.take_zero, List.map_nil,
      List.append_nil, List.mem_singleton] at h
    rw [h, return_position' r]
    congr 1
    refine (getElem_singleton_of ?_ _ _).symm
    rw [hb]
    rfl

theorem retPrior_nil {side : Fin 4} {odd : Bool} {frame : NativeFrame} {len col : Nat}
    {extra : Bool} {k : Nat} (he : extra = true) (hk : k = 0) {q : Position 3}
    (h : q ∈ retPrior side odd frame len col extra k) : False := by
  subst he hk
  simp [retPrior] at h

theorem pieces_step {l l' : List StringMove} {F F' : NativeFrame} {i j : Nat} (hi : i < l.length)
    (hj : j = i + 1) (htake : l'.take j = l.take (i+1)) (hF : F' = F) {q : Position 3}
    (h : q ∈ (l'.take j).map fun m => F'.place m.1) :
    q ∈ (l.take i).map (fun m => F.place m.1) ∨ q = F.place l[i].1 := by
  rw [htake, hF] at h
  exact prefix_step hi h

theorem dispatch_pending {parent child : Dispatch.Occurrence}
    (h : Dispatch.PendingRefinement parent child) :
    parent.frame = child.frame ∧ parent.source.moves.take (parent.index.val+1) =
      child.source.moves.take (parent.index.val+1) := by
  unfold Dispatch.PendingRefinement at h
  unfold Dispatch.Occurrence.frame
  split at h
  next root phase c before root' phase' c' after hp hc =>
    obtain ⟨hr, hph, -, -, -, -, ht⟩ := h
    refine ⟨?_, ht⟩
    rw [hp, hc]
    subst hr
    show root.phaseFrame phase.val = root.phaseFrame phase'.val
    rw [hph]
  · exact h.elim

theorem fanBranch_first {parent child : Dispatch.Occurrence} (h : Dispatch.FanBranch parent child) :
    child.index.val = 0 := by
  unfold Dispatch.FanBranch at h
  split at h
  · exact h.2.1
  · exact h.elim

theorem outgoingJoin_first {parent : Dispatch.Occurrence} {child : Occurrence}
    (h : Dispatch.OutgoingJoin parent child) : child.index.val = 0 := by
  unfold Dispatch.OutgoingJoin at h
  split at h
  · exact h.2.2.2.2.1
  · exact h.elim

theorem outgoing_pending {parent child : Occurrence} (h : PendingRefinement parent child) :
    (parent.source.moves parent.frame.turn).take (parent.index.val+1) =
      (child.source.moves child.frame.turn).take (parent.index.val+1) := by
  unfold PendingRefinement at h
  split at h
  · exact h.2.2.2.2.2.2.2
  · exact h.elim

theorem dispatch_prior_step {before after : Dispatch.Occurrence}
    (h : Dispatch.SourceSuccessor before after) {q : Position 3}
    (hq : q ∈ (AuthSource.dispatch (code := code) (hcode := hcode) (hseed := hseed) after).prior) :
    q ∈ (AuthSource.dispatch (code := code) (hcode := hcode) (hseed := hseed) before).prior ∨
      q = before.position := by
  change q ∈ (after.source.moves.take after.index.val).map (fun m => after.frame.place m.1) at hq
  change q ∈ (before.source.moves.take before.index.val).map (fun m => before.frame.place m.1) ∨
    q = before.frame.place (before.source.moves[before.index.val]'before.index.isLt).1
  rcases h.graph with ⟨source, index, -⟩ | ⟨index, refine, -⟩ | ⟨-, -, first, -⟩ | ⟨branch⟩
  · refine pieces_step before.index.isLt index ?_ ?_ hq
    · rw [index, ← source]
    · unfold Dispatch.Occurrence.frame; rw [source]
  · obtain ⟨hF, htake⟩ := dispatch_pending refine
    exact pieces_step before.index.isLt index (index ▸ htake.symm) hF.symm hq
  · rw [first] at hq; exact (take_zero_map hq).elim
  · rw [fanBranch_first branch] at hq
    exact (take_zero_map hq).elim

theorem outgoing_prior_step {before after : Occurrence} (h : SourceSuccessor before after)
    {q : Position 3}
    (hq : q ∈ (AuthSource.outgoing (code := code) (hcode := hcode) (hseed := hseed) after).prior) :
    q ∈ (AuthSource.outgoing (code := code) (hcode := hcode) (hseed := hseed) before).prior ∨
      q = before.position := by
  change q ∈ ((after.source.moves after.frame.turn).take after.index.val).map
    (fun m => after.frame.place m.1) at hq
  change q ∈ ((before.source.moves before.frame.turn).take before.index.val).map
    (fun m => before.frame.place m.1) ∨
    q = before.frame.place ((before.source.moves before.frame.turn)[before.index.val]'
      before.index.isLt).1
  rcases h.graph with ⟨source, frame, index, -⟩ | ⟨frame, index, refine, -⟩ |
      ⟨-, -, -, first, -⟩ | ⟨-, -, first, -⟩
  · refine pieces_step before.index.isLt index ?_ frame.symm hq
    rw [index, ← source, ← frame]
  · exact pieces_step before.index.isLt index (index ▸ (outgoing_pending refine).symm)
      frame.symm hq
  · rw [first] at hq; exact (take_zero_map hq).elim
  · rw [first] at hq; exact (take_zero_map hq).elim

/-- **Prior step.** Along every source edge `s₀ → s`, a source-earlier cell of `s` is a
source-earlier cell of `s₀` or the cell of `s₀`. -/
theorem prior_step {ref : EntryRef} {s₀ s : AuthSource code hcode hseed}
    (h : AuthSourceEdge ref s₀ s) {q : Position 3} (hq : q ∈ s.prior) :
    q ∈ s₀.prior ∨ q = s₀.move.1 := by
  cases h with
  | receiver context before after edge => exact receiver_prior_step edge hq
  | receiverSelect context index after last word side parity frame column first =>
    change q ∈ (after.sourcePrefix.take after.slot.val).map Prod.fst at hq
    rw [first] at hq
    exact (take_zero_map hq).elim
  | selectStation before after oldChoice newChoice edge choice =>
    change q ∈ (after.sourcePrefix.take after.slot.val).map Prod.fst at hq
    change q ∈ (before.sourcePrefix.take before.slot.val).map Prod.fst ∨ q = before.position
    rcases edge with ⟨word, side, odd, frame, column, row, -, -, next⟩ | ⟨refinement, next⟩ |
      ⟨-, -, -, -, -, first, -, -, -⟩
    · rw [station_prior, next] at hq
      exact selPre_step' before side odd frame (congrArg (fun w => w.bits.length) word) column
        row hq
    · rw [next, ← refinement.2.2.2.2.2.2.2.2, station_full] at hq
      exact selPre_step before hq
    · rw [first] at hq
      exact (take_zero_map hq).elim
  | selectReset before after choice edge =>
    rw [return_prior] at hq
    exact (retPrior_nil edge.2.2.2.2.2.2.2.2.2.1 edge.2.2.2.2.2.2.2.2.2.2 hq).elim
  | selectReturn before after choice edge =>
    obtain ⟨word, side, odd, frame, column, -, -, -, -, hstep⟩ := edge
    rw [return_prior] at hq
    change q ∈ (AuthSource.selectReturn (code := code) (hcode := hcode) (hseed := hseed)
      before choice).prior ∨ q = before.position
    rw [return_prior]
    refine ret_prior_step before side odd frame (congrArg (fun w => w.bits.length) word) column
      ?_ hq
    rcases hstep with ⟨hx, hk⟩ | ⟨hb, ha, hlast, hk⟩
    · exact Or.inl ⟨hx, hk⟩
    · exact Or.inr ⟨hb, ha, hlast, hk⟩
  | selectDispatch before choice after root phase column trace piece body last word sender job
      version anchor side parity frame phaseZero columnZero first pending =>
    change q ∈ (after.source.moves.take after.index.val).map (fun m => after.frame.place m.1) at hq
    rw [first] at hq
    exact (take_zero_map hq).elim
  | dispatch before after edge => exact dispatch_prior_step edge hq
  | dispatchOutgoing before after edge =>
    change q ∈ ((after.source.moves after.frame.turn).take after.index.val).map
      (fun m => after.frame.place m.1) at hq
    rw [outgoingJoin_first edge.graph] at hq
    exact (take_zero_map hq).elim
  | outgoing before after edge => exact outgoing_prior_step edge hq
  | outgoingReceiver before context column index target last gate firstColumn first =>
    change q ∈ receiverPrior (hcode := hcode) (hseed := hseed) context (.q6 column index) at hq
    simp only [receiverPrior] at hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨d, hd, -⟩ := mem_q6_earlier context column hq
      omega
    · exact (cellsBefore_zero first hq).elim

/-- **SeedGate.** The seed Q6 first frame places the local gate `(-1,1,0)` at the seed gate
position of the same branch. -/
theorem seed_gate (b : Fin 4) :
    (seedQ6FirstFrame code hseed b).place (Tile.Checker.TreeStock.pos (-1) 1 0) =
      seedQ6GatePosition code hseed b := by
  unfold seedQ6FirstFrame seedQ6GatePosition Tile.Construction.Seed.MacroSeedDecode.placeR5
      Tile.Construction.Seed.Columns.gateCell
  simp only [NativeFrame.place]
  funext i
  fin_cases b <;> fin_cases i <;>
    simp [Position.translate, Tile.Construction.Seed.MacroSeedCensus.rho,
        Tile.Construction.Seed.MacroSeedLane.sideIdx, Tile.Construction.Native.QT.rhoPow,
        Tile.Construction.Native.QT.rho,
      Tile.Construction.Native.QT.comp, QuarterTurn.rotatePosition, Tile.Checker.TreeStock.pos,
          Matrix.vecHead,
      Matrix.vecTail, Tile.Construction.Seed.Columns.pos,
          Tile.Construction.Seed.MacroSeedCensus.pos] <;> ring

/-- An `Initial` source has no source-earlier cell. -/
theorem initial_prior {par self : EntryRef} {s : AuthSource code hcode hseed}
    (h : s.Initial par self) {q : Position 3} (hq : q ∈ s.prior) : False := by
  cases s with
  | receiver context role =>
    cases role with
    | q6 column index =>
      obtain ⟨-, -, -, -, -, -, -, -, hc, hi⟩ := h
      change q ∈ receiverPrior (hcode := hcode) (hseed := hseed) context (.q6 column index) at hq
      simp only [receiverPrior] at hq
      rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨d, hd, -⟩ := mem_q6_earlier context column hq
        omega
      · exact cellsBefore_zero hi hq
    | _ => exact (h : False).elim
  | _ => exact (h : False).elim

/-- An `Initial` source's predecessor cell is the seed gate of its anchor. -/
theorem initial_gate {par self : EntryRef} {s : AuthSource code hcode hseed}
    (h : s.Initial par self) :
    ∃ anchor : SeedQ6Anchor code hcode hseed,
      s.predCell = seedQ6GatePosition code hseed anchor.branch := by
  obtain ⟨context, role, hs, hpred⟩ := initial_predCell h
  subst hs
  cases role with
  | q6 column index =>
    obtain ⟨anchor, -, -, -, hframe, -⟩ := h
    refine ⟨anchor, ?_⟩
    rw [hpred]
    unfold ReceiverContext.gatePosition
    rw [← Tile.Construction.Tower.PredSeams.firstFrame_place, hframe, seed_gate]
  | _ => exact (h : False).elim

/-- Every recipe of a need is sited at the need: its writer's cell is the need cell, or the
need cell is a seed cell. -/
theorem recipe_site {target : Stage code} {need : Need}
    (r : Recipe code hcode hseed target need) :
    (∃ s, r.writer = some s ∧ s.move.1 = need.position) ∨
      ∃ tile, (simulator code hcode hseed).seed need.position = some tile := by
  cases r with
  | receiver context phase need writer allowed site => exact Or.inl ⟨_, rfl, site⟩
  | selectReceiver context data need writer allowed word side parity frame site =>
    exact Or.inl ⟨_, rfl, site⟩
  | incoming context phase need allowed gate writer target last gateRef sameSource frame site =>
    exact Or.inl ⟨_, rfl, site⟩
  | seed context phase need allowed anchor word receiver side frame gate tile present =>
    right
    refine ⟨tile, ?_⟩
    unfold Tile.Construction.Prefix.DecoderWitness.FullAtomAt at present
    exact present
  | dispatchPrevious root phase need writer previous site => exact Or.inl ⟨_, rfl, site⟩
  | selectPhaseZero root phase need zero final choice writer allowed word owner side parity frame
      body last site => exact Or.inl ⟨_, rfl, site⟩
  | fanOutgoing context frame need gate writer root live bay source word kind nativeFrame allowed
      site => exact Or.inl ⟨_, rfl, site⟩
  | outgoing context frame need gate writer target last sameSource sameFrame site =>
    exact Or.inl ⟨_, rfl, site⟩
  | delayFinal context frame need gate writer run deposit source target last allowed writerFrame
      site => exact Or.inl ⟨_, rfl, site⟩

section Tower

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

theorem node_move {c : history.NonseedOccurrence} (reg : AuthRegistration history c) :
    reg.source.move.1 = (history.placement c).position :=
  congrArg Prod.fst reg.node_eq

/-- An occurrence of smaller rank is placed in every finite past. -/
theorem placed_present {a c : history.NonseedOccurrence} (h : history.rank a < history.rank c)
    (past : history.FinitePast c) :
    past.state.1 (history.placement a).position = some (history.placement a).tile := by
  obtain ⟨state, prun⟩ := past
  exact prun.final_value_of_mem (simulator code hcode hseed)
    (Tile.Construction.Tower.KeptHistory.placement_mem_placementsBefore history (a := a) (b := c) h)

/-- Seed cells are occupied in every finite past. -/
theorem seed_present {c : history.NonseedOccurrence} (past : history.FinitePast c)
    {x : Position 3} {t : TileType 3 (GluePort String)}
    (h : (simulator code hcode hseed).seed x = some t) : past.state.1 x = some t := by
  obtain ⟨state, prun⟩ := past
  exact prun.isSubconfiguration (simulator code hcode hseed) x t h

/-- **PriorCellsEarlier** (the source analysis §6.2). On the corrected tower, every source-earlier
cell of a registered occurrence `p` is the cell of an occurrence of smaller rank. -/
theorem prior_cells_earlier {raw : RawSkeleton history} {N : Nat} (T : Tower raw N) :
    ∀ (k : Nat) (p : history.NonseedOccurrence) (hp : history.rank p < N),
      history.rank p = k → ∀ q ∈ (T.1 p hp).source.prior,
        ∃ a : history.NonseedOccurrence, history.rank a < history.rank p ∧
          (history.placement a).position = q := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro p hp hk q hq
    obtain ⟨-, ⟨-, hseedC, hbirthC⟩, -, -⟩ := T.2 p hp
    cases href : (raw.parent p).atom.ref with
    | seed a => exact (initial_prior (hseedC a href) hq).elim
    | birth m =>
      obtain ⟨par, hpp, -, he⟩ := hbirthC m href
      rcases prior_step he hq with h | h
      · obtain ⟨a, ha, hpos⟩ := ih (history.rank par) (hk ▸ hpp) par (lt_trans hpp hp) rfl q h
        exact ⟨a, lt_trans ha hpp, hpos⟩
      · exact ⟨par, hpp, (node_move _).symm.trans h.symm⟩

/-- **Lemma M** (`docs/r5-sender-fibre-proof.md` §2.3, the source analysis §6.2). On the corrected
tower, every blocked cell of a registered occurrence `p` is occupied in every finite past of every
later occurrence `c`. -/
theorem blk_occupied {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (p c : history.NonseedOccurrence) (hp : history.rank p < N)
    (hpc : history.rank p < history.rank c) (past : history.FinitePast c) (q : Position 3)
    (hq : q ∈ (T.1 p hp).source.Blk) : past.state.1 q ≠ none := by
  have occ : ∀ a : history.NonseedOccurrence, history.rank a < history.rank c →
      past.state.1 (history.placement a).position ≠ none := by
    intro a ha
    rw [placed_present ha past]
    exact Option.some_ne_none _
  have seedocc : ∀ x t, (simulator code hcode hseed).seed x = some t → past.state.1 x ≠ none := by
    intro x t h
    rw [seed_present past h]
    exact Option.some_ne_none _
  obtain ⟨-, ⟨-, hseedC, hbirthC⟩, -, hmat⟩ := T.2 p hp
  unfold AuthSource.Blk at hq
  rcases List.mem_cons.mp hq with hq | hq
  · subst hq
    cases href : (raw.parent p).atom.ref with
    | seed a =>
      obtain ⟨anchor, hg⟩ := initial_gate (hseedC a href)
      rw [hg]
      exact seedocc _ _ anchor.gate_present
    | birth m =>
      obtain ⟨par, hpp, -, he⟩ := hbirthC m href
      rw [← Tile.Construction.Tower.PredSeams.edge_predCell' he, node_move]
      exact occ par (lt_trans hpp hpc)
  rcases List.mem_append.mp hq with hq | hq
  · cases hst : stage (T.1 p hp).source with
    | none =>
      rw [hst] at hq
      simp at hq
    | some target =>
      rw [hst] at hq
      simp only [Option.elim] at hq
      obtain ⟨need, hneed, rfl⟩ := List.mem_map.mp hq
      obtain ⟨i, rfl⟩ := List.get_of_mem hneed
      obtain ⟨mp⟩ := hmat target hst
      rcases recipe_site (mp.recipe i) with ⟨s, hw, hsite⟩ | ⟨tile, hseedp⟩
      · have w := (mp.realized i).writer s hw
        rw [← hsite, ← w.source_eq, node_move]
        exact occ w.occurrence
          (lt_of_lt_of_le w.earlier (le_trans mp.at_or_before (le_of_lt hpc)))
      · exact seedocc _ _ hseedp
  · obtain ⟨a, ha, rfl⟩ := prior_cells_earlier T _ p hp rfl q hq
    exact occ a (lt_trans ha hpc)

end Tower

end

end Tile.Construction.Tower.BlockedOccupied



end

-- source: Tile.Construction.Tower.BirthStep
section

set_option autoImplicit false

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

namespace Tile.Construction.Tower.BirthStep

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Prefix.Source Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Tower.BirthChain

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

export Tile.Construction.Tower.BirthChain (EdgeData)

/-- **B5 along a `dispatch` edge**: the parent's prior binding, moved up. -/
theorem dispatch_root {raw : RawSkeleton history} {n : Nat} (T : Tower raw n)
    {c : history.NonseedOccurrence} (hc : history.rank c = n)
    (parent : history.NonseedOccurrence) (hp : history.rank parent < history.rank c)
    (before after : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence)
    (hbefore : (prevOf T c hc parent hp).source = .dispatch before)
    (hedge : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourceSuccessor before after) :
    SelectedRootBindingPrior (prevOf T c hc) after.source.root := by
  have hdata := T.2 parent (hc ▸ hp)
  have hb : (T.1 parent (hc ▸ hp)).source = .dispatch before := hbefore
  have hbind := hdata.1 before hb
  rw [← Tile.Construction.Dispatch.Anchor.root_of_successor hedge]
  exact selectedRootBindingPrior_mono hp (fun _ _ => rfl) hbind

end Tile.Construction.Tower.BirthStep



end

-- source: Tile.Construction.Tower.EntryAncestry
section

set_option autoImplicit false

namespace Tile.Construction.Tower.EntryAncestry

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {n : Nat}

/-- **The edge data of every tower registration.** -/
theorem back (T : Tower raw n) (a : history.NonseedOccurrence) (ha : history.rank a < n) :
    (∃ x, (raw.parent a).atom.ref = .seed x ∧
      (T.1 a ha).source.Initial (raw.parent a).atom.ref (.birth (history.rank a))) ∨
    ∃ (p : history.NonseedOccurrence) (hp : history.rank p < history.rank a),
      AuthSourceEdge (.birth (history.rank a)) (T.1 p (lt_trans hp ha)).source
        (T.1 a ha).source := by
  obtain ⟨-, hs, hb⟩ := (T.2 a ha).2.1
  cases href : (raw.parent a).atom.ref with
  | seed x =>
    left
    refine ⟨x, rfl, ?_⟩
    have h := hs x href
    rw [href] at h
    exact h
  | birth m =>
    right
    obtain ⟨p, hp, -, he⟩ := hb m href
    exact ⟨p, hp, he⟩

section Receiver

variable {ctx : ReceiverContext code}

end Receiver

end

end Tile.Construction.Tower.EntryAncestry



end

-- source: Tile.Construction.Passes.Cbp.Stock
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.Stock

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Cbp.StationLinks

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

/-- The heads of the live keys are extras. -/
theorem exitHeadB_mem (D : Data) {κ : Kind} (h : D.exitHeadB κ = true) :
    ∀ k ∈ D.liveKeys, D.head k ∈ D.extras := by
  intro k hk
  unfold Data.exitHeadB at h
  simp only [Bool.and_eq_true] at h
  have hf := of_decide_eq_true (List.all_eq_true.mp h.2 k hk)
  have hmem : D.head k ∈ D.extras.filter fun v => decide (v ym = some (D.resetClass, [k])) := by
    rw [hf]; exact List.mem_singleton_self _
  exact (List.mem_filter.mp hmem).1

theorem wf_head_mem {D : Data} (hW : D.WF) : ∀ k ∈ D.liveKeys, D.head k ∈ D.extras := by
  obtain ⟨x, -, -, -, hhd⟩ := wf_exits hW false false
  exact exitHeadB_mem D hhd

end Tile.Construction.Passes.Cbp.Stock



end

-- source: Tile.Construction.Select.GuideOccupied
section

set_option autoImplicit false

namespace Tile.Construction.Select.GuideOccupied

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Tower.EntryAncestry

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame WordVersion cbpData cbpStationOrigin EntryRef)

noncomputable section

/-- A non-last cell of a mapped list is the image of a non-last entry. -/
theorem exists_dropLast_of_map {α β : Type} (f : α → β) :
    ∀ (l : List α) {y : β}, y ∈ (l.map f).dropLast → ∃ x ∈ l.dropLast, f x = y
  | [], _, h => by simp only [List.map, List.dropLast, List.not_mem_nil] at h
  | [_], _, h => by simp only [List.map, List.dropLast, List.not_mem_nil] at h
  | a :: a' :: l, y, h => by
    simp only [List.map, List.dropLast, List.mem_cons] at h
    rcases h with h | h
    · exact ⟨a, by simp only [List.dropLast, List.mem_cons, true_or], h.symm⟩
    · obtain ⟨x, hx, hxy⟩ := exists_dropLast_of_map f (a' :: l) (by simpa only [List.map] using h)
      refine ⟨x, ?_, hxy⟩
      simp only [List.dropLast, List.mem_cons]
      exact Or.inr hx

/-- The guide cell `(31,8,6)` is a cell of the station polyline other than its last
(`Tile.Construction.Passes.Cbp.Level.Boxes.stationCorners`). -/
theorem guide_corner (odd b bp : Bool) :
    ((31, 8, 6) : ℤ × ℤ × ℤ) ∈ (Tile.Geometry.Segments.polyline
      (Tile.Construction.Passes.Cbp.Level.Boxes.stationCorners odd b bp)).dropLast := by
  cases odd <;> cases b <;> cases bp <;> decide +kernel

/-- Every station shape has a slot at `(31,8,6)` other than its last slot: the slot positions
are the station polyline (`Tile.Construction.Passes.Cbp.Level.Boxes.slotPts_polyline`). -/
theorem guide_slot_check (side : Fin 4) (odd b bp : Bool) :
    ((cbpData side odd).slots b bp).dropLast.any
      (fun x => decide (x.1 = Tile.Construction.Select.Select.pos 31 8 6)) = true := by
  rw [Tile.Construction.Passes.Out.OutgoingSource.cbpData_slots side odd]
  have h := guide_corner odd b bp
  rw [← Tile.Construction.Passes.Cbp.Level.Boxes.slotPts_polyline] at h
  obtain ⟨x, hx, hxe⟩ := exists_dropLast_of_map _ _ h
  refine List.any_eq_true.mpr ⟨x, hx, decide_eq_true ?_⟩
  exact Tile.Construction.Select.SlotGeometry.toPt_inj
      (hxe.trans (Tile.Construction.Select.SlotGeometry.toPt_pos 31 8 6).symm)

theorem guide_slot (side : Fin 4) (odd b bp : Bool) :
    ∃ x ∈ ((cbpData side odd).slots b bp).dropLast, x.1 =
        Tile.Construction.Select.Select.pos 31 8 6 := by
  obtain ⟨x, hx, h⟩ := List.any_eq_true.mp (guide_slot_check side odd b bp)
  exact ⟨x, hx, of_decide_eq_true h⟩

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {n : Nat}

end

end Tile.Construction.Select.GuideOccupied



end

-- source: Tile.Construction.Dispatch.GuideOccupied
section

set_option autoImplicit false

namespace Tile.Construction.Dispatch.GuideOccupied

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Tower.EntryAncestry

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame WordVersion cbpData cbpStationOrigin EntryRef CbpColumn)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Occurrence SourcePiece Root CbpExit)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {n : Nat}

/-- **Dispatch station ancestry.** -/
theorem station_anc (T : Tower raw n) :
    ∀ (k : Nat) (a : history.NonseedOccurrence) (ha : history.rank a < n), history.rank a = k →
      ∀ (d : Occurrence), (T.1 a ha).source = .dispatch d →
      ∀ (root : Root) (ph : Fin (root.content.n + 1))
        (col : Fin (root.phaseWord ph.val).bits.length)
        (tr : CbpColumn root.side (root.phaseParity ph.val) (root.phaseStart ph.val)
          (root.phaseWord ph.val).bits col),
        d.source = .cbpStation root ph col tr →
      ∀ j, j < col.val → DLast T root ph.val j := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro a ha hk d hs root ph col tr hd j hj
  rcases back T a ha with ⟨x, -, hinit⟩ | ⟨p, hp, he⟩
  · rw [hs] at hinit
    exact (hinit : False).elim
  · rw [hs] at he
    generalize hps : (T.1 p (lt_trans hp ha)).source = ps at he
    cases he with
    | selectDispatch before choice _ root' phase' column' trace' piece body last word sender job
        version anchor side parity frame phaseZero columnZero first pending =>
      rw [piece] at hd
      cases hd
      omega
    | dispatch before _ edge =>
      rcases edge.graph with ⟨source, index, choice⟩ | ⟨index, refine, choice⟩ |
        ⟨join, last, first, choice⟩ | ⟨branch⟩
      · exact ih (history.rank p) (hk ▸ hp) p _ rfl before hps root ph col tr
          (source.trans hd) j hj
      · unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.PendingRefinement at refine
        split at refine
        next root₀ ph₀ col₀ tr₀ root' ph' col' tr' hb hc =>
          rw [hd] at hc
          cases hc
          obtain ⟨hroot, hph, hcol, -⟩ := refine
          subst hroot
          have hph' : ph₀ = ph := Fin.ext hph
          subst hph'
          exact ih (history.rank p) (hk ▸ hp) p _ rfl before hps root₀ ph₀ col₀ tr₀ hb j
            (by omega)
        · exact refine.elim
      · obtain ⟨bs, hb⟩ : ∃ bs, before.source = bs := ⟨_, rfl⟩
        rw [hd, hb] at join
        cases join with
        | cbpNext _ _ c _ before' _ column control written =>
          rcases Nat.lt_succ_iff_lt_or_eq.mp (column ▸ hj) with hlt | heq
          · exact ih (history.rank p) (hk ▸ hp) p _ rfl before hps root ph c before' hb j hlt
          · exact ⟨before, ph, c, before', ⟨p, _, hps⟩, hb, rfl, heq.symm, last⟩
        | cbpPhase _ _ next exit key step output c first trace =>
          omega
      · unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.FanBranch at branch
        split at branch
        next _ _ _ _ _ _ h2 =>
          rw [hd] at h2
          cases h2
        · exact branch.elim

/-- **Dispatch extra/return ancestry.** -/
theorem return_anc (T : Tower raw n) :
    ∀ (k : Nat) (a : history.NonseedOccurrence) (ha : history.rank a < n), history.rank a = k →
      ∀ (d : Occurrence), (T.1 a ha).source = .dispatch d →
      ∀ (root : Root) (ph : Fin (root.content.n + 1))
        (exit : CbpExit (root.phaseWord ph.val) root.side (root.phaseParity ph.val)
          (root.phaseStart ph.val)) (key : exit.key = root.phaseKey ph.val),
        (d.source = .cbpExtra root ph exit key ∨ d.source = .cbpReturn root ph exit key) →
      (∀ j, j ≤ exit.column.val → DLast T root ph.val j) ∧
      (d.source = .cbpReturn root ph exit key →
        ∃ e : Occurrence, Reg T (.dispatch e : AuthSource code hcode hseed) ∧
          e.source = .cbpExtra root ph exit key) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro a ha hk d hs root ph exit key hd
  rcases back T a ha with ⟨x, -, hinit⟩ | ⟨p, hp, he⟩
  · rw [hs] at hinit
    exact (hinit : False).elim
  · rw [hs] at he
    generalize hps : (T.1 p (lt_trans hp ha)).source = ps at he
    cases he with
    | selectDispatch before choice _ root' phase' column' trace' piece body last word sender job
        version anchor side parity frame phaseZero columnZero first pending =>
      rw [piece] at hd
      rcases hd with hd | hd <;> cases hd
    | dispatch before _ edge =>
      rcases edge.graph with ⟨source, index, choice⟩ | ⟨index, refine, choice⟩ |
        ⟨join, last, first, choice⟩ | ⟨branch⟩
      · have h := ih (history.rank p) (hk ▸ hp) p _ rfl before hps root ph exit key
          (by rw [source]; exact hd)
        refine ⟨h.1, fun hr => h.2 (source.trans hr)⟩
      · unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.PendingRefinement at refine
        split at refine
        next _ _ _ _ _ _ _ _ _ hc =>
          rcases hd with hd | hd <;> rw [hd] at hc <;> cases hc
        · exact refine.elim
      · obtain ⟨bs, hb⟩ : ∃ bs, before.source = bs := ⟨_, rfl⟩
        rcases hd with hd | hd
        · rw [hd, hb] at join
          cases join with
          | cbpReset =>
            refine ⟨fun j hj => ?_, fun h => by rw [hd] at h; cases h⟩
            rcases Nat.lt_or_eq_of_le hj with hlt | heq
            · exact station_anc T (history.rank p) p _ rfl before hps root ph exit.column
                exit.trace hb j hlt
            · exact ⟨before, ph, exit.column, exit.trace, ⟨p, _, hps⟩, hb, rfl, heq.symm, last⟩
        · rw [hd, hb] at join
          cases join with
          | cbpBody =>
            have h := ih (history.rank p) (hk ▸ hp) p _ rfl before hps root ph exit key (Or.inl hb)
            exact ⟨h.1, fun _ => ⟨before, ⟨p, _, hps⟩, hb⟩⟩
      · unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.FanBranch at branch
        split at branch
        next _ _ _ _ _ _ h2 =>
          rcases hd with hd | hd <;> rw [hd] at h2 <;> cases h2
        · exact branch.elim

/-- The guide of a last-slot dispatch station is one of its source-earlier cells. -/
theorem guide_mem_prior (d : Occurrence) (root : Root) (ph : Fin (root.content.n + 1))
    (col : Fin (root.phaseWord ph.val).bits.length)
    (tr : CbpColumn root.side (root.phaseParity ph.val) (root.phaseStart ph.val)
      (root.phaseWord ph.val).bits col)
    (hd : d.source = .cbpStation root ph col tr)
    (hlast : d.index.val + 1 = d.source.moves.length) :
    (root.phaseFrame ph.val).place (Position.translate
        (cbpStationOrigin root.side (root.phaseParity ph.val) (root.phaseWord ph.val).bits.length
          col.val) (Tile.Construction.Select.Select.pos 31 8 6)) ∈
      (AuthSource.dispatch d : AuthSource code hcode hseed).prior := by
  obtain ⟨x, hx, hx1⟩ := Tile.Construction.Select.GuideOccupied.guide_slot root.side
      (root.phaseParity ph.val)
    tr.row.b tr.row.bp
  change _ ∈ (d.source.moves.take d.index.val).map fun m => d.frame.place m.1
  have hframe : d.frame = root.phaseFrame ph.val := by
    unfold Occurrence.frame
    rw [hd]
    rfl
  rw [hframe]
  have hlen : d.source.moves.length =
      ((cbpData root.side (root.phaseParity ph.val)).slots tr.row.b tr.row.bp).length := by
    rw [hd]
    simp [SourcePiece.moves]
  have hidx : d.index.val = ((cbpData root.side (root.phaseParity ph.val)).slots
      tr.row.b tr.row.bp).length - 1 := by omega
  rw [hidx]
  generalize hm : d.source.moves = M at hlen
  rw [hd] at hm
  simp only [SourcePiece.moves] at hm
  rw [← hm, ← List.map_take, List.map_map, ← List.dropLast_eq_take]
  exact List.mem_map.mpr ⟨x, hx, by simp [hx1]⟩

end

end Tile.Construction.Dispatch.GuideOccupied



end

-- source: Tile.Construction.Select.SeamLifts
section

set_option autoImplicit false

namespace Tile.Construction.Select.SeamLifts

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef WordVersion NativeFrame)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

section Assembly

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- A birth-parent source witness, with its bindings, gives `EdgeData`.  No total ancestry. -/
theorem admit_birth (raw : RawSkeleton history)
    (c p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (prev : Prior history c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (s : AuthSource code hcode hseed)
    (node : s.move = ((history.placement c).position, (history.placement c).tile))
    (choice : s.ChoiceBound history c) (root : s.RootBound history c)
    (declared : s.DeclaredParent (.birth (history.rank p)))
    (edge : AuthSourceEdge (.birth (history.rank c)) (prev p hp).source s)
    (selected : ∀ d : DispatchOccurrence, s = .dispatch d →
      SelectedRootBindingPrior prev d.source.root) : Admitted raw c prev := by
  let reg : AuthRegistration history c := ⟨s, node, choice, root⟩
  refine ⟨reg, ?_, selected⟩
  refine ⟨?_, ?_, ?_⟩
  · change s.DeclaredParent (raw.parent c).atom.ref
    rw [hpar]
    exact declared
  · intro a ha
    rw [hpar] at ha
    cases ha
  · intro m hm
    have hpm : history.rank p = m := by
      rw [hpar] at hm
      exact EntryRef.birth.inj hm
    exact ⟨p, hp, hpm, edge⟩

end Assembly

section RootOf

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}

end RootOf

section S2

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} (raw : RawSkeleton history) (n : ℕ)
  (T : Tower raw n)

end S2

section Context

variable {code : CanonicalTargetCode 2} (hcode : code.Valid)

end Context

section SeedShape

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

open Tile.Construction.Seed.MacroSeedWord (seedCB seedProbe)

end SeedShape

end

end Tile.Construction.Select.SeamLifts



end

-- source: Tile.Construction.Select.InteriorLift
section

set_option autoImplicit false

namespace Tile.Construction.Select.InteriorLift

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- Positive R5 contact is symmetric across the shared face. -/
theorem bond_flip (u v : TileType 3 (GluePort String)) (e : Direction 3)
    (h : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw u v e) :
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw v u
        e.opposite := by
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (u e) (v e.opposite) at h
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (v e.opposite)
      (u e.opposite.opposite)
  rw [Direction.opposite_opposite]
  obtain ⟨l, hu, hv, hs⟩ := (GluePhysics.bond_pos_iff _ _ _).mp h
  exact (GluePhysics.bond_pos_iff _ _ _).mpr ⟨l, hv, hu, hs⟩

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

section Birth

variable {raw : RawSkeleton history} {n : Nat} (T : Tower raw n)
  (c : history.NonseedOccurrence) (hc : history.rank c = n)
  (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
  (hpar : (raw.parent c).atom.ref = .birth (history.rank p))

include hpar in
/-- **The birth contact.** The child is the neighbour of its registered parent across the
reversed raw-parent face, a U* stock tile in positive contact with the parent's tile there, at
a cell outside the parent's blocked cells. -/
theorem birth_contact :
    (history.placement c).position =
        nbr (prevOf T c hc p hp).source.move.1 (raw.parent c).direction.opposite ∧
      (history.placement c).tile ∈
          Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock ∧
      0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
          (prevOf T c hc p hp).source.move.2
        (history.placement c).tile (raw.parent c).direction.opposite ∧
      (history.placement c).position ∉ (prevOf T c hc p hp).source.Blk := by
  have hnode := (prevOf T c hc p hp).node_eq
  obtain ⟨hpos, htile⟩ := Tile.Construction.Invariant.ParentPresent.parentOf_node raw hpar
  obtain ⟨past⟩ := history.finitePast_nonempty c
  have hatt := Tile.Construction.Invariant.ParentPresent.past_canAttach c past
  have hadj := (raw.parent c).adjacent
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hnode]
    change (history.placement c).position =
      nbr (history.placement p).position (raw.parent c).direction.opposite
    rw [← hpos, ← hadj]
    exact (nbr_nbr_opposite _ _).symm
  · have h := hatt.1
    rw [Tile.Construction.Platform.Construction.simulator_stock] at h
    exact h
  · rw [hnode]
    change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (history.placement p).tile
      (history.placement c).tile (raw.parent c).direction.opposite
    have h := (raw.parent c).positive
    rw [Tile.Construction.Platform.Construction.simulator_glue, htile] at h
    exact bond_flip _ _ _ h
  · intro hq
    have hocc := Tile.Construction.Tower.BlockedOccupied.blk_occupied T p c (hc ▸ hp) hp past _ hq
    exact hocc hatt.2.1

end Birth

section Receiver

variable {raw : RawSkeleton history} {n : Nat} (T : Tower raw n)
  (c : history.NonseedOccurrence) (hc : history.rank c = n)
  (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
  (hpar : (raw.parent c).atom.ref = .birth (history.rank p))

end Receiver

end

end Tile.Construction.Select.InteriorLift



end

-- source: Tile.Construction.Return.KeyedReturnContact
section

set_option autoImplicit false

namespace Tile.Construction.Return.KeyedReturnContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute (Port Key Role sourceFaces spell)

open Tile.Construction.Passes.Out.BtermLiftJ (RT tileOf refSys refStock bodyM routeM blockers luTile standTile inDir recvR)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame)

open Tile.Construction.Family.OwnedFrame (turnJ)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

theorem place_nbr (f : NativeFrame) (p : Position 3) (e : Direction 3) :
    nbr (f.place p) (turnJ f.turn e) = f.place (nbr p e) :=
  (Tile.Construction.Intake.DeliveryLinks.place_step f p e).symm

end Tile.Construction.Return.KeyedReturnContact



end

-- source: Tile.Construction.Select.ReturnRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Select.ReturnRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin columnOrigin EntryRef)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit keyId)

open Tile.Construction.Family.SelectKeyedRoute (Port Key Role sourceFaces spell)

open Tile.Construction.Passes.Out.BtermLiftJ (bodyM blockers blockersL P sh headCell)

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Return.KeyedReturnContact (placeMove place_nbr)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

theorem cell_head (side : Fin 4) (odd : Bool) (L : Nat) (hL : 0 < L) :
    P (headCell (L - 1)) =
      Position.translate (cbpStationOrigin side odd L (L - 1))
          (Tile.Checker.TreeStock.pos 31 2 0) := by
  rw [Tile.Construction.Return.KeyedReturnLinks.origin_val side odd L (L - 1) (by omega)]
  funext axis
  fin_cases axis <;>
    simp [headCell, P, sh, Position.translate, Tile.Checker.TreeStock.pos] <;> omega

theorem cell_stop : P ((0, 8, 4) + sh 0) = Tile.Checker.TreeStock.pos (-1) 8 4 := by
  funext axis
  fin_cases axis <;> simp [P, sh, Tile.Checker.TreeStock.pos]

theorem cell_guide (side : Fin 4) (odd : Bool) (L j : Nat) (hj : j < L) :
    P ((0, 8, 6) + sh (j + 1)) =
      Position.translate (cbpStationOrigin side odd L j)
          (Tile.Construction.Select.Select.pos 31 8 6) := by
  rw [Tile.Construction.Return.KeyedReturnLinks.origin_val side odd L j hj]
  funext axis
  fin_cases axis <;>
    simp [P, sh, Position.translate, Tile.Checker.TreeStock.pos,
        Tile.Construction.Select.Select.pos] <;> omega

theorem cell_tail0 (side : Fin 4) (odd : Bool) (L : Nat) (hL : 0 < L) :
    nbr (Position.translate (cbpStationOrigin side odd L (L - 1))
        (Tile.Checker.TreeStock.pos 31 2 0))
        Tile.Construction.Family.SelectKeyedRoute.zp = P ((0, 2, 1) + sh (L - 1 + 1)) := by
  rw [Tile.Construction.Return.KeyedReturnLinks.origin_val side odd L (L - 1) (by omega)]
  funext axis
  fin_cases axis <;>
    simp [nbr, P, sh, Position.translate, Tile.Checker.TreeStock.pos, Direction.step,
      AxisSign.coefficient] <;> omega

/-- The key head has only its `-y` and `+z` faces. -/
theorem head_blank_check (side : Fin 4) (odd : Bool) (key : Key) :
    (directions 3).all (fun q => decide (q = Tile.Construction.Family.SelectKeyedRoute.ym) ||
      decide (q = Tile.Construction.Family.SelectKeyedRoute.zp) ||
      ((cbpData side odd).head (keyId key) q).isNone) = true := by
  -- The head of a live key is an extra (`wf_head_mem`), and the extras check
  -- (`Tile.Construction.Return.KeyedFibre.even_extras_ok`, `odd_extras_ok`) leaves only its `-y`
  -- and `+z` faces.
  have hkey : keyId key ∈ ([0, 1, 2, 3] : List ℕ) := by cases key <;> decide
  have hlive : keyId key ∈ (cbpData side odd).liveKeys := by
    rw [Tile.Construction.Passes.Cbp.Keys.installed_liveKeys side odd]
    exact hkey
  rw [List.all_eq_true]
  intro q _
  have hface : ∃ R, Tile.Construction.Return.KeyedFibre.extraFace R q
      ((cbpData side odd).head (keyId key) q) = true := by
    cases odd with
    | false =>
        exact ⟨37, Tile.Construction.Return.KeyedFibre.even_extras_ok side _
          (Tile.Construction.Passes.Cbp.Stock.wf_head_mem
              (Tile.Construction.Passes.Cbp.StationLinks.even_wf side) _ hlive) q⟩
    | true =>
        exact ⟨42, Tile.Construction.Return.KeyedFibre.odd_extras_ok side _
          (Tile.Construction.Passes.Cbp.Stock.wf_head_mem
              (Tile.Construction.Passes.Cbp.StationLinks.odd_wf side) _ hlive) q⟩
  obtain ⟨R, hR⟩ := hface
  generalize (cbpData side odd).head (keyId key) q = o at hR ⊢
  cases o with
  | none => simp
  | some L =>
      obtain ⟨c, vals⟩ := L
      simp only [Tile.Construction.Return.KeyedFibre.extraFace, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at hR
      rcases hR with ⟨⟨hq, -⟩, -⟩ | ⟨⟨hq, -⟩, -⟩ <;> simp [hq]

theorem head_blank (side : Fin 4) (odd : Bool) (key : Key) (q : Direction 3)
    (h1 : q ≠ Tile.Construction.Family.SelectKeyedRoute.ym)
        (h2 : q ≠ Tile.Construction.Family.SelectKeyedRoute.zp) :
    (cbpData side odd).head (keyId key) q = none := by
  have h := List.all_eq_true.mp (head_blank_check side odd key) q (mem_directions q)
  simp only [Bool.or_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at h
  rcases h with (h | h) | h
  · exact absurd h h1
  · exact absurd h h2
  · exact h

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- An earlier occurrence's cell is not the cell of a later birth. -/
theorem not_earlier_cell (c g : history.NonseedOccurrence) (hg : history.rank g < history.rank c)
    (h : (history.placement g).position = (history.placement c).position) : False := by
  obtain ⟨past⟩ := history.finitePast_nonempty c
  have hatt := Tile.Construction.Invariant.ParentPresent.past_canAttach c past
  have hv : past.state.1 (history.placement c).position = none := hatt.2.1
  have hpl := Tile.Construction.Tower.BlockedOccupied.placed_present hg past
  rw [h, hv] at hpl
  cases hpl

variable {raw : RawSkeleton history} {n : Nat}

end

end Tile.Construction.Select.ReturnRegistration



end

-- source: Tile.Construction.Dispatch.ReturnRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Dispatch.ReturnRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts Tile.Construction.Tower.EntryAncestry

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin EntryRef CbpColumn)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit keyId Occurrence SourcePiece)

open Tile.Construction.Family.SelectKeyedRoute (Port Key Role sourceFaces spell)

open Tile.Construction.Passes.Out.BtermLiftJ (bodyM blockers blockersL P sh headCell)

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Return.KeyedReturnContact (placeMove place_nbr)

open Tile.Construction.Select.ReturnRegistration (cell_head cell_stop cell_guide cell_tail0 head_blank not_earlier_cell)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

theorem returnMoves_length {word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion}
    {side : Fin 4} {odd : Bool}
    {start : Nat} (exit : CbpExit word side odd start) :
    exit.returnMoves.length = (bodyM (word.bits.length - 1)).length := by
  simp [CbpExit.returnMoves]

theorem returnMoves_get {word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion}
    {side : Fin 4} {odd : Bool}
    {start : Nat} (exit : CbpExit word side odd start) (i : Nat)
    (h : i < exit.returnMoves.length) :
    exit.returnMoves[i]'h =
      (((bodyM (word.bits.length - 1))[i]'(returnMoves_length exit ▸ h)).1,
        Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
          (GlueLift.liftTile (spell side odd exit.key)
            ((bodyM (word.bits.length - 1))[i]'(returnMoves_length exit ▸ h)).2)) := by
  simp [CbpExit.returnMoves]

theorem phaseFrame_turn (root : Root) (k : Nat) :
    (root.phaseFrame k).turn = Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex root.side :=
        root.frame_eq

/-- Local geometry of a source step, placed: the child's input face looks back at the parent
and both facing faces carry one label. -/
theorem succ_geometry {α β : Type} (F : NativeFrame) (j : Fin 4) (hj : F.turn = j)
    (x y : Position 3) (out : Direction 3)
    (hxy : nbr x out = y) (ta : PhysicalTile 3 α) (tb : PhysicalTile 3 β) (ga : α → String)
    (gb : β → String) (s : String) (ha : (ta out).map ga = some s)
    (hb : (tb out.opposite).map gb = some s) :
    nbr (F.place y) (F.direction (Tile.Construction.Select.Select.routeDirection y x)) = F.place x ∧
      ∃ g : String,
        Tile.Construction.Frames.Frozen.tile j (GlueLift.liftTile gb tb)
            (F.direction (Tile.Construction.Select.Select.routeDirection y x)) = some g ∧
        Tile.Construction.Frames.Frozen.tile j (GlueLift.liftTile ga ta)
            (F.direction (Tile.Construction.Select.Select.routeDirection y x)).opposite =
                some g := by
  subst hj
  have hyx : nbr y out.opposite = x := by
    rw [← hxy]
    exact nbr_nbr_opposite _ _
  have hrd : Tile.Construction.Select.Select.routeDirection y x = out.opposite :=
    Tile.Construction.Orientation.SelectInput.routeDirection_eq_of_nbr y x out.opposite hyx
  rw [hrd]
  refine ⟨?_, Tile.Construction.Frames.Frozen.label F.turn s, ?_, ?_⟩
  · rw [← hyx]
    exact place_nbr F y out.opposite
  · change Tile.Construction.Frames.Frozen.tile F.turn _ (turnJ F.turn out.opposite) = _
    rw [Tile.Construction.Family.OwnedFrame.tile_face, GlueLift.liftTile_apply, hb]
    rfl
  · change Tile.Construction.Frames.Frozen.tile F.turn _ (turnJ F.turn out.opposite).opposite = _
    rw [Tile.Construction.Family.OwnedFrame.tile_face_opp, Direction.opposite_opposite,
        GlueLift.liftTile_apply, ha]
    rfl

theorem cell_pred (O : Position 3) :
    nbr (Position.translate O (Tile.Construction.Select.Select.pos 31 2 0))
        Tile.Construction.Family.SelectKeyedRoute.ym =
      Position.translate O (Tile.Construction.Select.Select.pos 31 1 0) := by
  funext axis
  fin_cases axis <;>
    simp [nbr, Position.translate, Tile.Construction.Select.Select.pos, Direction.step,
        AxisSign.coefficient,
      Matrix.vecHead, Matrix.vecTail] <;>
    omega

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {n : Nat}

theorem prior_mem_Blk (d : Occurrence) (q : Position 3)
    (h : q ∈ (d.source.moves.take d.index.val).map fun m => d.frame.place m.1) :
    q ∈ (AuthSource.dispatch d : AuthSource code hcode hseed).Blk := by
  unfold AuthSource.Blk
  exact List.mem_cons_of_mem _ (List.mem_append_right _ h)

/-- An occurrence registered in the tower below `c` occupies its cell before `c`. -/
theorem reg_cell (T : Tower raw n) (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (e : Occurrence) (hreg : Reg T (.dispatch e : AuthSource code hcode hseed))
    (h : e.position = (history.placement c).position) : False := by
  obtain ⟨a, ha, hsa⟩ := hreg
  have hnode := (T.1 a ha).node_eq
  rw [hsa] at hnode
  have hpos : (history.placement a).position = e.position := (congrArg Prod.fst hnode).symm
  exact not_earlier_cell c a (by omega) (hpos.trans h)

theorem guide_cell (T : Tower raw n) (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (root : Root) (ph : Fin (root.content.n + 1)) (j : Nat)
    (hreg : Tile.Construction.Dispatch.GuideOccupied.DLast (code := code) (hcode := hcode)
        (hseed := hseed)
      T root ph.val j)
    (h : (root.phaseFrame ph.val).place (Position.translate
        (cbpStationOrigin root.side (root.phaseParity ph.val) (root.phaseWord ph.val).bits.length j)
        (Tile.Construction.Select.Select.pos 31 8 6)) = (history.placement c).position) :
            False := by
  obtain ⟨d', ph', col', tr', ⟨a, ha, hsa⟩, hd', hph, hcol, hlast⟩ := hreg
  have hq := Tile.Construction.Dispatch.GuideOccupied.guide_mem_prior (code := code)
      (hcode := hcode)
    (hseed := hseed) d' root ph' col' tr' hd' hlast
  rw [hcol] at hq
  rw [hph] at hq
  rw [← hsa] at hq
  obtain ⟨g, hg, hgpos⟩ := Tile.Construction.Tower.BlockedOccupied.prior_cells_earlier T _ a ha rfl
      _ hq
  exact not_earlier_cell c g (by omega) (hgpos.trans h)

theorem choiceStep_of_eq (a b : Occurrence) (h : b.choice = a.choice) :
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.ChoiceStep a b := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.ChoiceStep
  rw [← h]
  rcases b.choice with _ | r <;> simp

theorem stop_mem_Blk (d : Occurrence) (root : Root) (ph : Fin (root.content.n + 1))
    (exit : CbpExit (root.phaseWord ph.val) root.side (root.phaseParity ph.val)
      (root.phaseStart ph.val)) (key : exit.key = root.phaseKey ph.val)
    (hd : d.source = .cbpReturn root ph exit key) :
    (root.phaseFrame ph.val).place (Tile.Checker.TreeStock.pos (-1) 8 4) ∈
      (AuthSource.dispatch d : AuthSource code hcode hseed).Blk := by
  unfold AuthSource.Blk
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  have hst : stage (AuthSource.dispatch d : AuthSource code hcode hseed) =
      some (.dispatch root (.cbp ph)) := by
    obtain ⟨dref, dpar, dsrc, didx, dch, dceq⟩ := d
    simp only at hd
    subst hd
    rfl
  rw [hst]
  change _ ∈ (needs hcode hseed (.dispatch root (.cbp ph))).map Need.position
  unfold needs
  refine List.mem_map.mpr ⟨⟨.stop, (root.phaseFrame ph.val).place
    (Tile.Checker.TreeStock.pos (-1) 8 4)⟩, ?_, rfl⟩
  simp [strip]

/-- **The child of a dispatch CBP extra or non-final return cell.** -/
theorem dispatch_return_node (T : Tower raw n) (c : history.NonseedOccurrence)
    (hc : history.rank c = n) (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (d : Occurrence) (hs : (prevOf T c hc p hp).source = .dispatch d)
    (root : Root) (ph : Fin (root.content.n + 1))
    (exit : CbpExit (root.phaseWord ph.val) root.side (root.phaseParity ph.val)
      (root.phaseStart ph.val)) (key : exit.key = root.phaseKey ph.val)
    (hd : d.source = .cbpExtra root ph exit key ∨
      (d.source = .cbpReturn root ph exit key ∧ d.index.val + 1 < d.source.moves.length)) :
    ∃ after : Occurrence, Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourceSuccessor d
        after ∧
      after.ref = .birth (history.rank c) ∧ after.parent = d.ref ∧
      after.source = .cbpReturn root ph exit key ∧ after.choice = d.choice ∧
      ((history.placement c).position, (history.placement c).tile) =
        (after.position, after.tile) := by
  obtain ⟨position, stock, positive, fresh⟩ := Tile.Construction.Select.InteriorLift.birth_contact T
      c hc p hp hpar
  rw [hs] at position positive fresh
  have hp' : history.rank p < n := by omega
  have hs' : (T.1 p hp').source = .dispatch d := hs
  have hL : 0 < (root.phaseWord ph.val).bits.length := by have := exit.final; omega
  have hcol : exit.column.val = (root.phaseWord ph.val).bits.length - 1 := by
    have := exit.final; omega
  have hanc := Tile.Construction.Dispatch.GuideOccupied.return_anc T _ p hp' rfl d hs' root ph exit
      key
    (hd.imp id And.left)
  obtain ⟨dref, dpar, dsrc, didx, dch, dceq⟩ := d
  simp only at hd hanc
  rcases hd with hd | ⟨hd, hlast⟩ <;> subst hd
  · -- the extra
    obtain ⟨i0, hi0⟩ := didx
    have h0 : i0 = 0 := by
      have := hi0
      simp [SourcePiece.moves, CbpExit.extraMoves] at this
      omega
    subst h0
    set F := root.phaseFrame ph.val with hF
    set j := Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex root.side with hj
    set O := cbpStationOrigin root.side (root.phaseParity ph.val)
      (root.phaseWord ph.val).bits.length exit.column.val with hO
    have hmpos : (AuthSource.dispatch (⟨dref, dpar, .cbpExtra root ph exit key, ⟨0, hi0⟩, dch,
        dceq⟩ :
        Occurrence) : AuthSource code hcode hseed).move.1 =
        F.place (Position.translate O (Tile.Construction.Select.Select.pos 31 2 0)) := rfl
    have hdtile : (⟨dref, dpar, .cbpExtra root ph exit key, ⟨0, hi0⟩, dch, dceq⟩ :
        Occurrence).tile =
        Tile.Construction.Frames.Frozen.tile j (GlueLift.liftTile
          (fun l => Tile.Construction.Family.SelectSpelling.spell root.side
              (root.phaseParity ph.val, l))
          ((cbpData root.side (root.phaseParity ph.val)).head (keyId exit.key))) := by
      change Tile.Construction.Frames.Frozen.tile j (GlueLift.liftTile
          (fun l => Tile.Construction.Family.SelectSpelling.spell root.side
              (root.phaseParity ph.val, l))
          ((cbpData root.side (root.phaseParity ph.val)).head
            ((cbpData root.side (root.phaseParity ph.val)).keyOf exit.trace.row.t))) = _
      rw [exit.live]
    have hmtile : (AuthSource.dispatch (⟨dref, dpar, .cbpExtra root ph exit key, ⟨0, hi0⟩, dch,
        dceq⟩ :
        Occurrence) : AuthSource code hcode hseed).move.2 =
        Tile.Construction.Frames.Frozen.tile j (GlueLift.liftTile
          (fun l => Tile.Construction.Family.SelectSpelling.spell root.side
              (root.phaseParity ph.val, l))
          ((cbpData root.side (root.phaseParity ph.val)).head (keyId exit.key))) := hdtile
    have hpred : (AuthSource.dispatch (⟨dref, dpar, .cbpExtra root ph exit key, ⟨0, hi0⟩, dch,
        dceq⟩ :
        Occurrence) : AuthSource code hcode hseed).predCell =
        F.place (Position.translate O (Tile.Construction.Select.Select.pos 31 1 0)) := rfl
    rw [hmpos] at position
    rw [hmtile] at positive
    obtain ⟨e, he⟩ : ∃ e, turnJ j e = (raw.parent c).direction.opposite :=
      ⟨_, Equiv.apply_symm_apply _ _⟩
    rw [← he] at positive position
    obtain ⟨l, hX, hT⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ positive
    rw [Tile.Construction.Family.OwnedFrame.tile_face, GlueLift.liftTile_apply] at hX
    have hnb : ∀ q, nbr (F.place (Position.translate O
        (Tile.Construction.Select.Select.pos 31 2 0))) (turnJ j q) =
        F.place (nbr (Position.translate O (Tile.Construction.Select.Select.pos 31 2 0)) q) := by
      intro q
      rw [hj, ← phaseFrame_turn root ph.val]
      exact place_nbr F _ q
    by_cases hym : e = Tile.Construction.Family.SelectKeyedRoute.ym
    · exfalso
      subst hym
      apply fresh
      rw [position, hnb, cell_pred, ← hpred]
      exact Tile.Construction.Tower.PredCell.predCell_mem_Blk _
    by_cases hzp : e = Tile.Construction.Family.SelectKeyedRoute.zp
    · subst hzp
      rw [Tile.Construction.Return.KeyedReturnLinks.head_zp, Option.map_some] at hX
      have hopp : (turnJ j Tile.Construction.Family.SelectKeyedRoute.zp).opposite =
          turnJ j Tile.Construction.Family.SelectKeyedRoute.zm :=
        (Tile.Construction.Family.OwnedFrame.turnJ_opp _
            Tile.Construction.Family.SelectKeyedRoute.zp).symm
      rw [hopp, ← Option.some.inj hX] at hT
      have hc' := Tile.Construction.Return.KeyedFibre.star_fibre root.side (root.phaseParity ph.val)
          exit.key
        (.tailEdge 0) (by decide) _ stock _ hT
      have hs'' : (Tile.Construction.Return.KeyedFibre.σ root.side).symm
          (turnJ j Tile.Construction.Family.SelectKeyedRoute.zm) =
          Tile.Construction.Family.SelectKeyedRoute.zm := Equiv.symm_apply_apply _ _
      rw [Tile.Construction.Return.KeyedFibre.Concl, hs''] at hc'
      have hxt : (history.placement c).tile =
          Tile.Construction.Return.KeyedFibre.keyedTile root.side (root.phaseParity ph.val) exit.key
              (.tailRest 0) := by
        rcases hc' with ⟨r', hr', hxr⟩ | ⟨-, hz⟩
        · rcases Tile.Construction.Passes.Out.BtermLiftJ.face_spec (.role r') _ _ hr' with ⟨h1, -⟩ | h2
          · simp only [Tile.Construction.Passes.Out.BtermLiftJ.recvR,
              Tile.Construction.Passes.Out.BtermLiftJ.RT.role.injEq] at h1
            subst h1
            exact hxr
          · exact absurd h2 (by decide)
        · exact absurd hz (by decide)
      obtain ⟨C, hC⟩ := Tile.Construction.Return.KeyedReturnLinks.bodyM_cons
          ((root.phaseWord ph.val).bits.length - 1)
      have hb0 : 0 < exit.returnMoves.length := by
        rw [returnMoves_length, hC]; simp
      have hget0 := returnMoves_get exit 0 hb0
      rw [Tile.Construction.Return.KeyedReturnLinks.getElem_zero_of_eq hC] at hget0
      let after : Occurrence := ⟨.birth (history.rank c), dref, .cbpReturn root ph exit key,
        ⟨0, hb0⟩, dch, dceq⟩
      have hapos : after.position = F.place (P ((0, 2, 1) +
          sh ((root.phaseWord ph.val).bits.length - 1 + 1))) := by
        change F.place (exit.returnMoves[0]'hb0).1 = _
        rw [hget0]
        rfl
      have hatile : after.tile = Tile.Construction.Frames.Frozen.tile j (GlueLift.liftTile
          (spell root.side (root.phaseParity ph.val) exit.key) (sourceFaces (.tailRest 0))) := by
        change (exit.returnMoves[0]'hb0).2 = _
        rw [hget0]
        rfl
      have hcell : nbr (Position.translate O (Tile.Construction.Select.Select.pos 31 2 0))
          Tile.Construction.Family.SelectKeyedRoute.zp =
          P ((0, 2, 1) + sh ((root.phaseWord ph.val).bits.length - 1 + 1)) := by
        rw [hO, hcol]
        exact cell_tail0 root.side (root.phaseParity ph.val) _ hL
      have hgeo := succ_geometry F j (phaseFrame_turn root ph.val)
        (Position.translate O (Tile.Construction.Select.Select.pos 31 2 0))
        (P ((0, 2, 1) + sh ((root.phaseWord ph.val).bits.length - 1 + 1)))
        Tile.Construction.Family.SelectKeyedRoute.zp hcell
        ((cbpData root.side (root.phaseParity ph.val)).head (keyId exit.key))
        (sourceFaces (.tailRest 0))
        (fun l => Tile.Construction.Family.SelectSpelling.spell root.side
            (root.phaseParity ph.val, l))
        (spell root.side (root.phaseParity ph.val) exit.key)
        (spell root.side (root.phaseParity ph.val) exit.key (.tailEdge 0))
        (Tile.Construction.Return.KeyedReturnLinks.head_zp _ _ _) (by
          have h := Tile.Construction.Return.KeyedReturnLinks.tail0_zm
          change sourceFaces (.tailRest 0) Tile.Construction.Family.SelectKeyedRoute.zm = _ at h
          change Option.map _
              (sourceFaces (.tailRest 0) Tile.Construction.Family.SelectKeyedRoute.zm) = _
          rw [h]
          rfl)
      have hin : after.inputFace = F.direction (Tile.Construction.Select.Select.routeDirection
          (P ((0, 2, 1) + sh ((root.phaseWord ph.val).bits.length - 1 + 1)))
          (Position.translate O (Tile.Construction.Select.Select.pos 31 2 0))) := by
        change F.direction (Tile.Construction.Select.Select.routeDirection
            (exit.returnMoves[0]'hb0).1
          (Position.translate O (Tile.Construction.Select.Select.pos 31 2 0))) = _
        rw [hget0]
        rfl
      refine ⟨after, ⟨?_, rfl, ?_, ?_, ?_⟩, rfl, rfl, rfl, rfl, ?_⟩
      · refine .join _ _ (.cbpBody root ph exit key) ?_ rfl ?_
        · rfl
        · rfl
      · rfl
      · rw [hin, hapos]
        exact hgeo.1
      · obtain ⟨g, hg1, hg2⟩ := hgeo.2
        refine ⟨g, ?_, ?_⟩
        · rw [hin, hatile]
          exact hg1
        · rw [hin, hdtile]
          exact hg2
      · refine Prod.ext ?_ ?_
        · rw [position, hnb, hcell, hapos]
        · rw [hxt, hatile]
          rfl
    · exfalso
      rw [head_blank root.side (root.phaseParity ph.val) exit.key e hym hzp] at hX
      cases hX
  · -- a return body cell
    set F := root.phaseFrame ph.val with hF
    set j := Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex root.side with hj
    obtain ⟨i, hi⟩ := didx
    have hlast' : i + 1 < exit.returnMoves.length := hlast
    have hiB : i + 1 < (bodyM ((root.phaseWord ph.val).bits.length - 1)).length := by
      rw [← returnMoves_length exit]; exact hlast'
    have hget := returnMoves_get exit i hi
    have hget1 := returnMoves_get exit (i + 1) hlast'
    have hpos : (AuthSource.dispatch (⟨dref, dpar, .cbpReturn root ph exit key, ⟨i, hi⟩, dch,
        dceq⟩ :
        Occurrence) : AuthSource code hcode hseed).move.1 =
        (placeMove root.side (root.phaseParity ph.val) exit.key F
          ((bodyM ((root.phaseWord ph.val).bits.length - 1))[i]'(by omega))).1 := by
      change F.place (exit.returnMoves[i]'hi).1 = _
      rw [hget]
      rfl
    have hdtile : (⟨dref, dpar, .cbpReturn root ph exit key, ⟨i, hi⟩, dch, dceq⟩ :
        Occurrence).tile =
        (placeMove root.side (root.phaseParity ph.val) exit.key F
          ((bodyM ((root.phaseWord ph.val).bits.length - 1))[i]'(by omega))).2 := by
      change (exit.returnMoves[i]'hi).2 = _
      rw [hget]
      rfl
    have htile : (AuthSource.dispatch (⟨dref, dpar, .cbpReturn root ph exit key, ⟨i, hi⟩, dch,
        dceq⟩ :
        Occurrence) : AuthSource code hcode hseed).move.2 =
        (placeMove root.side (root.phaseParity ph.val) exit.key F
          ((bodyM ((root.phaseWord ph.val).bits.length - 1))[i]'(by omega))).2 := hdtile
    rw [htile] at positive
    rw [hpos] at position
    rcases Tile.Construction.Return.KeyedReturnContact.body_contact root.side
        (root.phaseParity ph.val) exit.key F
        (phaseFrame_turn root ph.val) ((root.phaseWord ph.val).bits.length - 1) i hiB
        (history.placement c).tile stock _ positive with
      ⟨hnb, hxt⟩ | ⟨q, hq, hnb⟩ | ⟨q, hq, hnb⟩
    · let after : Occurrence := ⟨.birth (history.rank c), dref, .cbpReturn root ph exit key,
        ⟨i + 1, hlast'⟩, dch, dceq⟩
      have hapos : after.position = (placeMove root.side (root.phaseParity ph.val) exit.key F
          ((bodyM ((root.phaseWord ph.val).bits.length - 1))[i + 1]'hiB)).1 := by
        change F.place (exit.returnMoves[i + 1]'hlast').1 = _
        rw [hget1]
        rfl
      have hatile : after.tile = (placeMove root.side (root.phaseParity ph.val) exit.key F
          ((bodyM ((root.phaseWord ph.val).bits.length - 1))[i + 1]'hiB)).2 := by
        change (exit.returnMoves[i + 1]'hlast').2 = _
        rw [hget1]
        rfl
      have hpl : after.predecessorLocal =
          ((bodyM ((root.phaseWord ph.val).bits.length - 1))[i]'(by omega)).1 := by
        rw [Occurrence.predecessorLocal,
          dif_neg (show ¬ after.index.val = 0 from Nat.succ_ne_zero i)]
        change (exit.returnMoves[i]'hi).1 = _
        rw [hget]
      have hin : after.inputFace = F.direction (Tile.Construction.Select.Select.routeDirection
          ((bodyM ((root.phaseWord ph.val).bits.length - 1))[i + 1]'hiB).1
          ((bodyM ((root.phaseWord ph.val).bits.length - 1))[i]'(by omega)).1) := by
        rw [Occurrence.inputFace, hpl]
        change F.direction (Tile.Construction.Select.Select.routeDirection
            (exit.returnMoves[i + 1]'hlast').1 _) = _
        rw [hget1]
      obtain ⟨out, l, hxy, ha, hb⟩ := Tile.Construction.Return.KeyedReturnLinks.body_chain
        ((root.phaseWord ph.val).bits.length - 1) i hiB
      have hgeo := succ_geometry F j (phaseFrame_turn root ph.val)
        ((bodyM ((root.phaseWord ph.val).bits.length - 1))[i]'(by omega)).1
        ((bodyM ((root.phaseWord ph.val).bits.length - 1))[i + 1]'hiB).1 out hxy
        ((bodyM ((root.phaseWord ph.val).bits.length - 1))[i]'(by omega)).2
        ((bodyM ((root.phaseWord ph.val).bits.length - 1))[i + 1]'hiB).2
        (spell root.side (root.phaseParity ph.val) exit.key)
        (spell root.side (root.phaseParity ph.val) exit.key)
        (spell root.side (root.phaseParity ph.val) exit.key l)
        (by rw [ha]; rfl) (by rw [hb]; rfl)
      refine ⟨after, ⟨?_, rfl, ?_, ?_, ?_⟩, rfl, rfl, rfl, rfl, ?_⟩
      · exact .serial _ _ rfl rfl (choiceStep_of_eq _ _ rfl)
      · change F.place (exit.returnMoves[i]'hi).1 = F.place after.predecessorLocal
        rw [hpl, hget]
      · rw [hin, hapos]
        change _ = F.place (exit.returnMoves[i]'hi).1
        rw [hget]
        exact hgeo.1
      · obtain ⟨g, hg1, hg2⟩ := hgeo.2
        refine ⟨g, ?_, ?_⟩
        · rw [hin, hatile]
          exact hg1
        · rw [hin, hdtile]
          exact hg2
      · refine Prod.ext ?_ ?_
        · rw [position, hnb, hapos]
        · rw [hxt, hatile]
    · exfalso
      have hcp := position.trans hnb
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
      simp only [blockersL, List.mem_cons, List.mem_map, List.mem_range] at hc'
      rcases hc' with rfl | rfl | ⟨k, hk, rfl⟩
      · obtain ⟨e, hreg, he⟩ := hanc.2 rfl
        apply reg_cell T c hc e hreg
        rw [hcp, cell_head root.side (root.phaseParity ph.val) _ hL, ← hcol]
        obtain ⟨eref, epar, esrc, ⟨ei, hei⟩, ech, eceq⟩ := e
        simp only at he
        subst he
        have he0 : ei = 0 := by
          have := hei
          simp [SourcePiece.moves, CbpExit.extraMoves] at this
          omega
        subst he0
        rfl
      · apply fresh
        rw [hcp, cell_stop]
        exact stop_mem_Blk _ root ph exit key rfl
      · apply guide_cell T c hc root ph k (hanc.1 k (by omega))
        rw [hcp, cell_guide root.side (root.phaseParity ph.val) _ k (by omega)]
        try rfl
    · exfalso
      apply fresh
      rw [position, hnb]
      apply prior_mem_Blk
      change _ ∈ (exit.returnMoves.take i).map _
      simp only [CbpExit.returnMoves, ← List.map_take, List.map_map]
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
      exact List.mem_map.mpr ⟨y, hy, rfl⟩

/-- The choice binding of the extra or a return cell is that of the exit: it moves to the next
return cell of the same exit with the same retained choice. -/
theorem bind_transfer (D A : Occurrence) (root : Root) (ph : Fin (root.content.n + 1))
    (exit : CbpExit (root.phaseWord ph.val) root.side (root.phaseParity ph.val)
      (root.phaseStart ph.val)) (key : exit.key = root.phaseKey ph.val)
    (hD : D.source = .cbpExtra root ph exit key ∨ D.source = .cbpReturn root ph exit key)
    (hA : A.source = .cbpReturn root ph exit key) (hch : A.choice = D.choice)
    (seed : RawAssembly 3 (GluePort String))
    (event : Nat → Option (Position 3 × PhysicalTile 3 String))
    (h : D.ChoiceBinding seed event) : A.ChoiceBinding seed event := by
  obtain ⟨dref, dpar, dsrc, didx, dch, dceq⟩ := D
  obtain ⟨aref, apar, asrc, aidx, ach, aceq⟩ := A
  simp only at hD hA hch
  subst hA hch
  rcases hD with hD | hD <;> subst hD <;> rcases ach with _ | ref <;> first | trivial | exact h

/-- **Dispatch CBP extra / return parent.**  A birth whose registered raw parent is a dispatch
CBP extra or a non-final keyed-return cell is admitted, as the next return cell of the same
exit, along `AuthSourceEdge.dispatch`. -/
theorem raw_dispatch_return_admitted_proof (raw : RawSkeleton history) {n : Nat} (T : Tower raw n)
    (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (d : Occurrence) (hs : (prevOf T c hc p hp).source = .dispatch d)
    (root : Root) (ph : Fin (root.content.n + 1))
    (exit : CbpExit (root.phaseWord ph.val) root.side (root.phaseParity ph.val)
      (root.phaseStart ph.val)) (key : exit.key = root.phaseKey ph.val)
    (hd : d.source = .cbpExtra root ph exit key ∨
      (d.source = .cbpReturn root ph exit key ∧ d.index.val + 1 < d.source.moves.length)) :
    Admitted raw c (prevOf T c hc) := by
  obtain ⟨after, succ, href, hparent, hsrc, hch, node⟩ :=
    dispatch_return_node T c hc p hp hpar d hs root ph exit key hd
  have hcb := (prevOf T c hc p hp).choice_bound
  rw [hs] at hcb
  obtain ⟨hdref, hbind, hearl⟩ := hcb
  refine admit_birth raw c p hp (prevOf T c hc) hpar (.dispatch after) node.symm
    ⟨href, ?_, ?_⟩ trivial ?_ ?_ ?_
  · exact bind_transfer d after root ph exit key (hd.imp id And.left) hsrc hch _ _ hbind
  · intro ref h
    rw [hch] at h
    left
    rcases hearl ref h with h1 | h1
    · cases ref with
      | seed _ => trivial
      | birth k =>
        change k < history.rank c
        have : k < history.rank p := h1
        omega
    · rw [h1, hdref]
      exact hp
  · change after.parent = _
    rw [hparent, hdref]
  · rw [hs]
    exact AuthSourceEdge.dispatch d after succ
  · intro d' h'
    cases h'
    exact Tile.Construction.Tower.BirthStep.dispatch_root T hc p hp d after hs succ

end

end Tile.Construction.Dispatch.ReturnRegistration



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Dispatch in
open Tile.Construction.Dispatch.ReturnRegistration in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Tower.BirthChain in
open Tile.Construction.Tower.BirthStep in
open Tile.Construction.Select.SeamLifts in
open Tile.Construction.Tower.EntryAncestry in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial in
open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin EntryRef CbpColumn) in
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit keyId Occurrence SourcePiece) in
open Tile.Construction.Family.SelectKeyedRoute (Port Key Role sourceFaces spell) in
open Tile.Construction.Passes.Out.BtermLiftJ (bodyM blockers blockersL P sh headCell) in
open Tile.Construction.Family.OwnedFrame (turnJ) in
open Tile.Construction.Return.KeyedReturnContact (placeMove) in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} {finish : (simulator code hcode hseed).State} {history : SourceHistory code hcode hseed finish} (raw : RawSkeleton history) {n : Nat} (T : Tower raw n) (c : history.NonseedOccurrence) (hc : history.rank c = n) (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c) (hpar : (raw.parent c).atom.ref = .birth (history.rank p)) (d : Occurrence) (hs : (prevOf T c hc p hp).source = .dispatch d) (root : Root) (ph : Fin (root.content.n + 1)) (exit : CbpExit (root.phaseWord ph.val) root.side (root.phaseParity ph.val)
      (root.phaseStart ph.val)) (key : exit.key = root.phaseKey ph.val) (hd : d.source = .cbpExtra root ph exit key ∨
      (d.source = .cbpReturn root ph exit key ∧ d.index.val + 1 < d.source.moves.length)),
    Admitted raw c (prevOf T c hc) :=
  @Tile.Construction.Dispatch.ReturnRegistration.raw_dispatch_return_admitted_proof
end
