-- Prove2me | solution 1 for Tile.Construction.Orientation.OrientationCertificate.fup_case
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-27T21:20:11.206403+00:00
-- url     : https://prove2.me/submissions/052ef5d6-3319-4d40-b583-e8d44b63c594

import Theorems.hex_13.hex_21.Thm_Tile_Construction_Passes_Fan_SpellInj_spell_injective
import Theorems.hex_02.hex_e0.Thm_Tile_Construction_Passes_Fup_G4SpellInj_spellFam_injective
import Theorems.hex_a3.hex_26.Thm_Tile_Construction_Passes_Cbp_FupFace_station_class_lt
import Theorems.hex_ef.hex_1a.Thm_Tile_Construction_Passes_Fup_CheckRun_fupCheck_true
import Definitions.hex_7f.hex_3e.Def_Tile_Construction_Orientation_OrientationCertificate
import Theorems.hex_39.hex_e2.Thm_Tile_Construction_Family_FNs_fanNs_owner
import Theorems.hex_c5.hex_82.Thm_Tile_Construction_Family_FNs_fupNs_owner
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Mathlib.Data.String.Basic
import Mathlib.Data.List.Basic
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
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic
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
import Init.Data.List.Lemmas
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Bool
import Init.Data.Cast
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Int.Basic
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.OfFn
import Init.Data.Zero
import Init.GetElem
import Aesop.Search.Queue
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Data.PNat.Xgcd
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Init.Data.BitVec.Basic
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Fin.Lemmas
import Init.Data.Function
import Init.Data.Int.DivMod.Basic
import Init.Data.List.Attach
import Init.Data.List.Perm
import Init.Data.List.Zip
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Option.Basic
import Init.Data.Ord.Basic
import Init.Data.String.Lemmas.StringOrder
import Init.Data.Sum.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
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
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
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
import Mathlib.Data.List.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Monad
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.SProd
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.Order.Basic
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.PropInstances
import Mathlib.Order.RelIso.Basic
import Mathlib.Tactic.NormNum.Result
import Batteries.Data.Fin.Lemmas
import Init.Classical
import Init.Control.Basic
import Init.Control.Id
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.BasicAux
import Init.Data.List.Sort.Basic
import Init.Data.List.Sublist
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
import Init.Ext
import Init.Tactics
import Init.Util
import Init.WFExtrinsicFix
import Lean
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Notation.Prod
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
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Option.NAry
import Mathlib.Data.PNat.Notation
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rel
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Operations
import Mathlib.Logic.Basic
import Mathlib.Logic.ExistsUnique
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Directed
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Fin.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.Lex
import Mathlib.Order.Notation
import Mathlib.Order.OrderDual
import Mathlib.Order.PiLex
import Mathlib.Order.RelClasses
import Mathlib.Order.SetNotation
import Mathlib.Order.SuccPred.Basic
import Mathlib.Order.TypeTags
import Mathlib.Order.WithBot
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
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
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.Disjoint
import Mathlib.Order.Heyting.Basic
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
import Lean.Elab.Tactic.Omega
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.Tauto
import Lean.Elab.Tactic
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Multiset.Fold
import Mathlib.Logic.Nonempty
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Nat
import Init.Coe
import Init.Control.Reader
import Init.Control.StateRef
import Init.Data.BitVec.BasicAux
import Init.Data.Format.Basic
import Init.Data.Format.Instances
import Init.Data.Hashable
import Init.Data.Iterators.Combinators.FilterMap
import Init.Data.Iterators.Combinators.Monadic.FilterMap
import Init.Data.Iterators.PostconditionMonad
import Init.Data.Nat.Power2.Basic
import Init.Data.Option.BasicAux
import Init.Data.Ord.UInt
import Init.Data.String.Lemmas.Pattern.TakeDrop.String
import Init.Data.ToString.Name
import Init.Dynamic
import Init.Meta.Defs
import Init.SimpLemmas
import Init.System.IOError
import Init.System.ST
import Mathlib.Data.Nat.Nth
import Mathlib.Tactic.SplitIfs
import Std.Data.DHashMap.Basic
import Std.Data.DHashMap.Internal.Defs
import Std.Data.DHashMap.Raw
import Std.Data.DHashMap.RawDef
import Std.Data.DTreeMap.Basic
import Std.Data.DTreeMap.Internal.Def
import Std.Data.DTreeMap.Internal.Operations
import Std.Data.DTreeMap.Internal.Queries
import Std.Data.HashMap.Basic
import Std.Data.TreeMap.Basic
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

/-- The bounded substring check excludes every valid UTF-8 match position. -/
theorem noMatchRange_sound (s pattern : String) (hp : pattern ≠ "") (lo hi : Nat)
    (check : NoMatchRange s pattern lo hi) (p : s.toSlice.Pos)
    (hlo : lo ≤ p.offset.byteIdx) (hhi : p.offset.byteIdx < hi) :
    ¬ MatchesAt pattern p := by
  intro hm
  obtain ⟨q, hq⟩ := matchesAt_iff_exists_isLongestMatchAt.mp hm
  have hoff := ForwardStringSearcher.offset_of_isLongestMatchAt hp hq
  have heq := (ForwardStringSearcher.isLongestMatchAt_iff_extract hp).mp hq
  have hbound : p.offset.byteIdx < s.utf8ByteSize + 1 := by
    have h := p.le_endPos
    simp only [Slice.Pos.le_iff, Pos.Raw.le_iff, Slice.offset_endPos,
      Slice.byteIdx_rawEndPos, String.utf8ByteSize_toSlice] at h
    omega
  apply check ⟨p.offset.byteIdx, hbound⟩ hlo hhi
  simpa [hoff] using heq

/-- Replacing an absent nonempty pattern leaves a nonempty literal unchanged. -/
theorem replace_of_noMatch (s pattern replacement : String) (hp : pattern ≠ "")
    (hs : 0 < s.utf8ByteSize) (check : NoMatchRange s pattern 0 s.utf8ByteSize) :
    s.replace pattern replacement = s := by
  have hlt : s.toSlice.startPos < s.toSlice.endPos := by
    simpa [Slice.Pos.lt_iff, Pos.Raw.lt_iff] using hs
  have valid : IsValidSearchFrom pattern s.toSlice.startPos
      [.rejected s.toSlice.startPos s.toSlice.endPos] := by
    apply IsValidSearchFrom.mismatched hlt
    · intro p _ hhi
      apply noMatchRange_sound s pattern hp 0 s.utf8ByteSize check p (Nat.zero_le _)
      simpa [Slice.Pos.lt_iff, Pos.Raw.lt_iff] using hhi
    · exact .endPos
  rw [replace_of_certificate s pattern replacement hp _ valid]
  simp only [output, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
    chunk, String.append_empty]
  rw [← Slice.slice_eq_slice! (h := Std.le_of_lt hlt)]
  simp

end Tile.Construction.Labels.StringReplaceCertificate



end

-- source: Tile.Checker.LocatedTree
section

set_option autoImplicit false

namespace Tile.Checker

namespace LocatedTree

variable {D : Nat → Type} {α : Type}

/-- Every rendered subtree has its intrinsic interval length. -/
@[simp] theorem render_size (f : (i : Nat) → D i → α)
    {lo n : Nat} (t : LocatedTree D lo n) : (render f t).size = n := by
  cases t <;> rfl

/-- Well-formed numeric sizes require no generated certificate: they follow
by structural induction from the interval-indexed constructors. -/
theorem render_wf (f : (i : Nat) → D i → α)
    {lo n : Nat} (t : LocatedTree D lo n) : (render f t).wfB = true := by
  induction t with
  | leaf => rfl
  | node l v r hl hr =>
      simp [render, IndexTree.T.wfB, hl, hr]

/-- A property proved for arbitrary descriptor constructors holds at the
actual absolute lookup index. This gives exact preimage bounds when a
distinguished descriptor constructor exists only at its prescribed index. -/
theorem lookup_property (f : (i : Nat) → D i → α)
    (P : Nat → α → Prop) (hf : ∀ i d, P i (f i d))
    {lo n : Nat} (t : LocatedTree D lo n) {i : Nat} {x : α}
    (h : (render f t).get? i = some x) : P (lo + i) x := by
  induction t generalizing i with
  | leaf => simp [render, IndexTree.T.get?] at h
  | @node lo nl nr l v r hl hr =>
      simp only [render, IndexTree.T.get?, render_size] at h
      split_ifs at h with hlt heq
      · exact hl h
      · have hx : f (lo + nl) v = x := Option.some.inj h
        subst x
        simpa only [heq] using hf (lo + nl) v
      · have hp := hr h
        have hi : lo + nl + 1 + (i - nl - 1) = lo + i := by omega
        simpa only [hi] using hp

/-- Public arrays can be defined from the same rendered tree. This equation
connects their actual Lean lookup to the structural lookup; no comparison
with a historical literal array or external regression is a premise. -/
theorem array_lookup_eq (f : (i : Nat) → D i → α)
    {lo n : Nat} (t : LocatedTree D lo n) (i : Nat) :
    (render f t).toList.toArray[i]? = (render f t).get? i := by
  rw [List.getElem?_toArray]
  exact ((render f t).get?_eq (render_wf f t) i).symm

/-- Transfer a constructor property through the actual public array
representation, retaining the absolute ordinal of the lookup. -/
theorem array_lookup_property (f : (i : Nat) → D i → α)
    (P : Nat → α → Prop) (hf : ∀ i d, P i (f i d))
    {lo n : Nat} (t : LocatedTree D lo n) {i : Nat} {x : α}
    (h : (render f t).toList.toArray[i]? = some x) : P (lo + i) x := by
  rw [array_lookup_eq] at h
  exact lookup_property f P hf t h

end LocatedTree

end Tile.Checker



end

-- source: Tile.Checker.CBPDescriptor
section

set_option autoImplicit false

namespace Tile.Checker.CBPDescriptor

/-- The CBP template namespace premise follows from the same constructors
that establish the store-class alternatives. -/
theorem Template.namespaced {odd : Bool} {i : Nat} (d : Template odd i) :
    ∃ rest, (Template.render i d).2.2 = "c43-r1-BF0:" ++ rest := by
  cases d with
  | nonStore ar km h body =>
      refine ⟨h.suffix ++ body, ?_⟩
      simp only [Template.render, Head.text, String.append_assoc]
      exact String.append_assoc.symm
  | store role => exact ⟨role.body, rfl⟩

/-- Namespace preservation also applies directly to the public arrays. -/
theorem template_array_namespaced {odd : Bool} {n : Nat}
    (t : LocatedTree (Template odd) 0 n) {i : Nat} {value : Nat × Bool × String}
    (h : (t.render Template.render).toList.toArray[i]? = some value) :
    ∃ rest, value.2.2 = "c43-r1-BF0:" ++ rest := by
  exact LocatedTree.array_lookup_property Template.render
    (fun _ value => ∃ rest, value.2.2 = "c43-r1-BF0:" ++ rest)
    (fun _ d => d.namespaced) t h

/-- Every private spelling is generated by one of the original allowed
namespace forms. This theorem does not traverse a generated private array. -/
theorem Private.namespaced (d : Private) :
    (∃ rest, d.render = "c43-r1-BF0:" ++ rest) ∨
    (∃ rest, d.render = "c43-r1-FUP0:" ++ rest) ∨
    d.render = lftText false ∨ d.render = lftText true := by
  cases d with
  | nonStore h body =>
      refine Or.inl ⟨h.suffix ++ body, ?_⟩
      simp only [Private.render, Head.text, String.append_assoc]
      exact String.append_assoc.symm
  | fup body => exact Or.inr (Or.inl ⟨body, rfl⟩)
  | lft odd => cases odd <;> simp [Private.render]

/-- A public private-array lookup has an actual descriptor preimage. The
consumer may eliminate its three constructors to recover both namespace and
non-store-head alternatives, without ASCII assumptions on its payload. -/
theorem private_array_descriptor {n : Nat}
    (t : LocatedTree (fun _ => Private) 0 n) {i : Nat} {value : String}
    (h : (t.render (fun _ d => d.render)).toList.toArray[i]? = some value) :
    ∃ d : Private, value = d.render := by
  exact LocatedTree.array_lookup_property (fun _ d => d.render)
    (fun _ value => ∃ d : Private, value = d.render)
    (fun _ d => ⟨d, rfl⟩) t h

end Tile.Checker.CBPDescriptor



end

-- source: Tile.Construction.Family.Inventory
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

attribute [instance] Tile.Construction.Family.Family.fintype

namespace Family

variable {Label : Type} [DecidableEq Label]

set_option backward.isDefEq.respectTransparency false in
theorem stock_ofFinset (T : Finset (PhysicalTile 3 Label)) : (ofFinset T).stock = T := by
  ext t
  simp only [stock, ofFinset, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨s, hs⟩ => hs ▸ s.2, fun ht => ⟨⟨t, ht⟩, rfl⟩⟩

theorem stock_lift {Label₀ : Type} [DecidableEq Label₀] (ι : Label₀ → Label)
    (F : Family Label₀) : (F.lift ι).stock = F.stock.image (GlueLift.liftTile ι) :=
  stock_map _ F

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

end Tile.Construction.Family.Inventory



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

/-- Source faces obey the grammar by endpoint provenance, without a stock scan. -/
theorem sourceFaces_portFace (r : Role) (d : Direction 3) (p : Port)
    (h : sourceFaces r d = some p) : PortFace d p := by
  cases r with
  | tailRest i =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [PortFace]
    · unfold outgoing
      split_ifs <;> simp [PortFace]
  | lower ph i =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold incoming
      split_ifs <;> simp [PortFace]
    · unfold outgoing
      split_ifs <;> simp [PortFace]
  | west i =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold incoming
      split_ifs <;> simp [PortFace, Direction.opposite, AxisSign.opposite]
    · unfold outgoing
      split_ifs <;> simp [PortFace]
  | head i =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold incoming
      split_ifs <;> simp [PortFace]
    · unfold outgoing
      split_ifs <;> simp [PortFace]
  | tailFork | middleFork =>
    simp only [sourceFaces] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst p; simp_all [PortFace]

/-- All source-family faces satisfy the direct grammar. -/
theorem stringFamily_faceLabelsIn (side : Fin 4) :
    (stringFamily side).FaceLabelsIn (baseAllows side) := by
  intro i d s h
  obtain ⟨p, hp, hs⟩ := Option.map_eq_some_iff.mp h
  exact ⟨i.parity, i.key, p, sourceFaces_portFace i.role d p hp, hs⟩

end Tile.Construction.Family.SelectKeyedRoute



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

-- source: Tile.Construction.Passes.Fan.String
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.String

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.Spelling

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

theorem stock_sourceFamily (side : Fin 4) :
    (sourceFamily side).stock =
      ownFamily.stock.image (Tile.ATAM.GlueLift.liftTile (labelName side)) :=
  Tile.Construction.Family.Family.stock_lift _ _

theorem mem_sourceFamily_iff (side : Fin 4) (t : PhysicalTile 3 String) :
    t ∈ (sourceFamily side).stock ↔
      ∃ s ∈ ownFamily.stock,
        Tile.ATAM.GlueLift.liftTile (labelName side) s = t := by
  rw [stock_sourceFamily]
  exact Finset.mem_image

theorem stock_family (side : Fin 4) :
    (family side).stock =
      (sourceFamily side).stock.image (Tile.Construction.Frames.Frozen.tile (outerFrame side)) :=
  Tile.Construction.Frames.Frozen.stock_family _ _

theorem mem_family_iff (side : Fin 4) (t : PhysicalTile 3 String) :
    t ∈ (family side).stock ↔
      ∃ s ∈ (sourceFamily side).stock,
        Tile.Construction.Frames.Frozen.tile (outerFrame side) s = t := by
  rw [stock_family]
  exact Finset.mem_image

end Tile.Construction.Passes.Fan.String



end

-- source: Tile.Construction.Passes.Fan.Orientation
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Orientation

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralGuide (Pt toward guidePoints sourcePoint)

open Tile.Construction.Passes.Fan.StructuralStore (tile2)

theorem opp_ne (d : Direction 3) : d.opposite ≠ d := by
  revert d; decide

/-- The receiving face of an oriented tile is unique. -/
theorem oriented_unique {t : PhysicalTile 3 Label} {d0 d : Direction 3} (h : Oriented t d0)
    {g : Label} (hd : t d = some g) (hr : recv g = d) : d = d0 := by
  by_contra hne
  have := h.2 d g hne hd
  rw [hr] at this
  exact opp_ne d this.symm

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

/-- A face carrying a label received there is the input. -/
theorem input_of_recv {t : PhysicalTile 3 Label} (ht : t ∈
    Tile.Construction.Passes.Fan.String.ownFamily.stock)
    {d : Direction 3} {g : Label} (hd : t d = some g) (hr : recv g = d) : d = input t :=
  oriented_unique (input_spec t ht) hd hr

end Tile.Construction.Passes.Fan.Orientation



end

-- source: Tile.Construction.Passes.Cbp.DescriptorFacts
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp

open Tile.Construction.Family.SelectSpelling Tile.Checker.CBPDescriptor

end Tile.Construction.Passes.Cbp

namespace Tile.Construction.Select.StoreSpelling

open Tile.Construction.Family.SelectSpelling Tile.Checker.CBPDescriptor

end Tile.Construction.Select.StoreSpelling

namespace Tile.Construction.Passes.Cbp.DescriptorFacts

open Tile.Construction.Family.SelectSpelling Tile.Checker.CBPDescriptor

/-- Both original quantified obligations follow from the shared descriptor
constructors and actual public-array lookups. -/
theorem cbpCodebookNamespaced : CBPCodebookNamespaced := by
  constructor
  · intro odd i value h
    cases odd
    · exact template_array_namespaced evenTemplatesDescTree h
    · exact template_array_namespaced oddTemplatesDescTree h
  · intro odd i value h
    have hd : ∃ descriptor : Private, value = descriptor.render := by
      cases odd
      · exact private_array_descriptor evenPrivateDescTree h
      · exact private_array_descriptor oddPrivateDescTree h
    obtain ⟨descriptor, rfl⟩ := hd
    exact descriptor.namespaced

end Tile.Construction.Passes.Cbp.DescriptorFacts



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

theorem fanTok_facts : ∀ side : Fin 4, ∃ h : 0 < (fanTok side).toByteArray.size,
    (fanTok side).toByteArray[0]'h = 70 := by decide

theorem bfTok_facts : ∀ side : Fin 4, ∃ h : 0 < (bfTok side).toByteArray.size,
    (bfTok side).toByteArray[0]'h = 66 := by decide

theorem fanTok_chunk : ∀ side : Fin 4, 0 < (fanTok side).utf8ByteSize ∧
    NoStartIn (fanTok side) "BF0" ∧ NoStartIn (fanTok side) (bfTok side) := by decide

theorem bfTok_chunk : ∀ side : Fin 4, 0 < (bfTok side).utf8ByteSize ∧
    NoStartIn (bfTok side) (fanTok side) ∧ NoStartIn "BF0" (fanTok side) := by decide

theorem fan0_chunk : 0 < "FAN0".utf8ByteSize ∧ ∀ side : Fin 4, NoStartIn "FAN0" (bfTok side) := by
  decide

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

/-- **The reverse replacement recovers the source rendering.** -/
theorem unSide_word (side : Fin 4) (w : List Piece) (hw : GoodW w) :
    unSide side (renderW (fanTok side) (bfTok side) w) = renderW "FAN0" "BF0" w := by
  obtain ⟨hF0, hFb⟩ := fanTok_facts side
  obtain ⟨hB0, hBb⟩ := bfTok_facts side
  unfold unSide
  rw [replace_fan (fanTok side) (bfTok side) "FAN0" w hw hF0 hFb
      ⟨(bfTok_chunk side).1, (bfTok_chunk side).2.1⟩]
  exact replace_bf "FAN0" (bfTok side) "BF0" w hw hB0 hBb ⟨fan0_chunk.1, fan0_chunk.2 side⟩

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

/-- **The reverse replacement recovers the source spelling.** -/
theorem unSide_labelName (side : Fin 4) (g : Label) :
    unSide side (Tile.Construction.Passes.Fan.String.labelName side g) = spell g := by
  rw [labelName_eq_word, unSide_word side _ (word_good g), spell_eq_word]

/-- **Equal side spellings have equal source spellings.** -/
theorem labelName_eq_spell (side : Fin 4) {g g' : Label}
    (h : Tile.Construction.Passes.Fan.String.labelName side g =
        Tile.Construction.Passes.Fan.String.labelName side g') : spell g = spell g' := by
  rw [← unSide_labelName side g, ← unSide_labelName side g', h]

end Tile.Construction.Passes.Fan.SpellWord



end

-- source: Tile.Construction.Passes.Fan.SpellInj
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.SpellInj

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

open Tile.Construction.Labels.ReplaceChunks (concat_cons concat_nil)

open Tile.Construction.Passes.Fan.SpellWord (ssn)

theorem apartL_ne {p q : List Char} (h : apartL p q = true) (a b : List Char) :
    p ++ a ≠ q ++ b := by
  induction p generalizing q with
  | nil => cases q <;> simp [apartL] at h
  | cons c cs ih =>
    cases q with
    | nil => simp [apartL] at h
    | cons d ds =>
      simp only [apartL, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
      intro he
      simp only [List.cons_append, List.cons.injEq] at he
      rcases h with h | h
      · exact h he.1
      · exact ih h he.2

theorem apart_ne {P Q : String} (h : Apart P Q) (a b : String) (he : P ++ a = Q ++ b) : False := by
  have ht := congrArg String.toList he
  simp only [String.toList_append] at ht
  exact apartL_ne h _ _ ht

section Peel

end Peel

/-- **The FAN side spelling is injective.** -/
theorem labelName_injective (side : Fin 4) : Function.Injective
    (Tile.Construction.Passes.Fan.String.labelName side) :=
  fun _ _ h => spell_injective (Tile.Construction.Passes.Fan.SpellWord.labelName_eq_spell side h)

end Tile.Construction.Passes.Fan.SpellInj



end

-- source: Tile.Construction.Passes.Fup.G4Codec
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4Codec

open Tile.Construction.Passes.Lift.Lift1J (Parity LL GLab tag')

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR tagR)

open Tile.Construction.Passes.Fup.TemplateTables (FLab idS stL rtL)

open Tile.Construction.Passes.Fup.TypedFamily (FupLab templates0 passLab bitDep fanRowT)

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort)

open Tile.Construction.Passes.Lift.Lft1Control (step)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Fup.G4CensusStation (northTop northShear returnCount returnBridgeHole returnShearHole readerLabs storeLabs returnLabs loLabs guideLabs forkLabs stationLabs)

open Tile.Construction.Passes.Fup.G4CensusShear (stationShearLabs stationAllLabs)

open Tile.Construction.Passes.Fup.G4CensusRoute (rangeBut tailLabs lowerLabs westLabs headLabs routeLabs)

open Tile.Construction.Passes.Fup.G4LabCensus (OccF flabsP)

theorem rank1_unrank1 (r h : ℕ) : rank1 (unrank1 r h) h = r := by
  unfold rank1 unrank1
  split_ifs <;> omega

theorem rank2_unrank2 (r h1 h2 : ℕ) : rank2 (unrank2 r h1 h2) h1 h2 = r := by
  unfold rank2 unrank2 rank1 unrank1
  split_ifs <;> omega

theorem bit_decide (m : ℕ) (hm : m < 2) : bit (decide (m = 1)) = m := by
  rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl <;> decide

theorem preBridge_eq (p : Parity) (b : Bool) :
    preBridge p b = nStore p + northTop b + nTerm p + (returnCount p b - 2) := rfl

theorem sizeP_eq (p : Parity) : sizeP p = routeOff p + 224 := by
  cases p <;> decide

/-- The sixteen blocks of `routeOf`. -/
theorem route_cases (r : ℕ) :
    r < 12 ∨ (12 ≤ r ∧ r < 41) ∨ (41 ≤ r ∧ r < 85) ∨ (85 ≤ r ∧ r < 129) ∨ (129 ≤ r ∧ r < 178) ∨
      (178 ≤ r ∧ r < 186) ∨ (186 ≤ r ∧ r < 194) ∨ (194 ≤ r ∧ r < 202) ∨ (202 ≤ r ∧ r < 210) ∨
      (210 ≤ r ∧ r < 218) ∨ r = 218 ∨ r = 219 ∨ r = 220 ∨ r = 221 ∨ r = 222 ∨ 223 ≤ r := by
  by_cases h0 : r < 12
  · exact Or.inl h0
  refine Or.inr ?_
  by_cases h1 : r < 41
  · exact Or.inl ⟨by omega, h1⟩
  refine Or.inr ?_
  by_cases h2 : r < 85
  · exact Or.inl ⟨by omega, h2⟩
  refine Or.inr ?_
  by_cases h3 : r < 129
  · exact Or.inl ⟨by omega, h3⟩
  refine Or.inr ?_
  by_cases h4 : r < 178
  · exact Or.inl ⟨by omega, h4⟩
  refine Or.inr ?_
  by_cases h5 : r < 186
  · exact Or.inl ⟨by omega, h5⟩
  refine Or.inr ?_
  by_cases h6 : r < 194
  · exact Or.inl ⟨by omega, h6⟩
  refine Or.inr ?_
  by_cases h7 : r < 202
  · exact Or.inl ⟨by omega, h7⟩
  refine Or.inr ?_
  by_cases h8 : r < 210
  · exact Or.inl ⟨by omega, h8⟩
  refine Or.inr ?_
  by_cases h9 : r < 218
  · exact Or.inl ⟨by omega, h9⟩
  refine Or.inr ?_
  by_cases h10 : r = 218
  · exact Or.inl h10
  refine Or.inr ?_
  by_cases h11 : r = 219
  · exact Or.inl h11
  refine Or.inr ?_
  by_cases h12 : r = 220
  · exact Or.inl h12
  refine Or.inr ?_
  by_cases h13 : r = 221
  · exact Or.inl h13
  refine Or.inr ?_
  by_cases h14 : r = 222
  · exact Or.inl h14
  refine Or.inr ?_
  omega

theorem routeOf_tail (r : ℕ) (h : r < 12) : routeOf r = .tailEdge r := by
  rw [routeOf, if_pos h]

theorem routeOf_west (r : ℕ) (h1 : 12 ≤ r) (h2 : r < 41) : routeOf r = .westEdge (r - 12) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_pos h2]

theorem routeOf_lowerT (r : ℕ) (h1 : 41 ≤ r) (h2 : r < 85) : routeOf r = .lowerEdge true
  (unrank2 (r - 41) 10 35) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_pos h2]

theorem routeOf_lowerF (r : ℕ) (h1 : 85 ≤ r) (h2 : r < 129) : routeOf r = .lowerEdge false
  (unrank2 (r - 85) 10 35) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_pos h2]

theorem routeOf_head (r : ℕ) (h1 : 129 ≤ r) (h2 : r < 178) : routeOf r = .headEdge (unrank1 (r -
  129) 11) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_pos h2]

theorem routeOf_shLT10 (r : ℕ) (h1 : 178 ≤ r) (h2 : r < 186) : routeOf r = .shear (.lowerEdge
  true 10) (r - 178) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_pos h2]

theorem routeOf_shLT35 (r : ℕ) (h1 : 186 ≤ r) (h2 : r < 194) : routeOf r = .shear (.lowerEdge
  true 35) (r - 186) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega), if_pos h2]

theorem routeOf_shLF10 (r : ℕ) (h1 : 194 ≤ r) (h2 : r < 202) : routeOf r = .shear (.lowerEdge
  false 10) (r - 194) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_pos h2]

theorem routeOf_shLF35 (r : ℕ) (h1 : 202 ≤ r) (h2 : r < 210) : routeOf r = .shear (.lowerEdge
  false 35) (r - 202) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_neg (show ¬ r < 202 by omega), if_pos h2]

theorem routeOf_shH (r : ℕ) (h1 : 210 ≤ r) (h2 : r < 218) : routeOf r = .shear (.headEdge 11) (r
  - 210) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_neg (show ¬ r < 202 by omega), if_neg (show ¬ r < 210
      by omega), if_pos h2]

theorem routeOf_218 (r : ℕ) (h : r = 218) : routeOf r = .lowerStart true := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_neg (show ¬ r < 202 by omega), if_neg (show ¬ r < 210
      by omega),
    if_neg (show ¬ r < 218 by omega), if_pos h]

theorem routeOf_219 (r : ℕ) (h : r = 219) : routeOf r = .lowerStart false := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_neg (show ¬ r < 202 by omega), if_neg (show ¬ r < 210
      by omega),
    if_neg (show ¬ r < 218 by omega), if_neg (show ¬ r = 218 by omega), if_pos h]

theorem routeOf_220 (r : ℕ) (h : r = 220) : routeOf r = .tailFork := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_neg (show ¬ r < 202 by omega), if_neg (show ¬ r < 210
      by omega),
    if_neg (show ¬ r < 218 by omega), if_neg (show ¬ r = 218 by omega), if_neg (show ¬ r = 219
      by omega), if_pos h]

theorem routeOf_221 (r : ℕ) (h : r = 221) : routeOf r = .upperStart := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_neg (show ¬ r < 202 by omega), if_neg (show ¬ r < 210
      by omega),
    if_neg (show ¬ r < 218 by omega), if_neg (show ¬ r = 218 by omega), if_neg (show ¬ r = 219
      by omega),
    if_neg (show ¬ r = 220 by omega), if_pos h]

theorem routeOf_222 (r : ℕ) (h : r = 222) : routeOf r = .westArrive := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_neg (show ¬ r < 202 by omega), if_neg (show ¬ r < 210
      by omega),
    if_neg (show ¬ r < 218 by omega), if_neg (show ¬ r = 218 by omega), if_neg (show ¬ r = 219
      by omega),
    if_neg (show ¬ r = 220 by omega), if_neg (show ¬ r = 221 by omega), if_pos h]

theorem routeOf_westIn (r : ℕ) (h : 223 ≤ r) : routeOf r = .westIn := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_neg (show ¬ r < 202 by omega), if_neg (show ¬ r < 210
      by omega),
    if_neg (show ¬ r < 218 by omega), if_neg (show ¬ r = 218 by omega), if_neg (show ¬ r = 219
      by omega),
    if_neg (show ¬ r = 220 by omega), if_neg (show ¬ r = 221 by omega), if_neg (show ¬ r = 222
      by omega)]

theorem fix_idx (p : Parity) : ∀ k, k < 15 → rdrIdx p (fixOf k) = lo0 p + k
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | 9, _ => rfl
  | 10, _ => rfl
  | 11, _ => rfl
  | 12, _ => rfl
  | 13, _ => rfl
  | 14, _ => rfl
  | _ + 15, h => absurd h (by omega)

theorem rdr_idx_of (p : Parity) (r : ℕ) (hr : r < rdrSize p) : rdrIdx p (rdrOf p r) = r := by
  have hs : rdrSize p = lo0 p + 15 + 62 := rfl
  unfold rdrOf
  split_ifs with h1 h2
  · cases p
    · rfl
    · change 3 * r / 3 = r
      omega
  · rw [fix_idx p _ h2]
    omega
  · change lo0 p + 15 + (r - lo0 p - 15) % 62 = r
    omega

theorem store_idx_of (p : Parity) (r : ℕ) (hr : r < nStore p) : storeIdx p (storeOf p r) = r := by
  cases p
  · have h : r < 2 := hr
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl <;> decide
  · have h : r < 3 := hr
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl <;> decide

theorem term_idx_of (p : Parity) (b : Bool) (k : ℕ) (hk : k < nTerm p) :
    prvIdx p b (termOf p k) = nStore p + northTop b + k := by
  cases p
  · have hk' : k < 4 := hk
    change prvIdx .even b (if k < 2 then LL.evenJog (fin2 k) else LL.evenDrop (fin2 (k - 2))) = _
    split_ifs with h
    · change nStore .even + northTop b + k % 2 = _
      omega
    · change nStore .even + northTop b + 2 + (k - 2) % 2 = _
      omega
  · rfl

theorem prv_idx_of (p : Parity) (b : Bool) (r : ℕ) (hr : r < prvSize p b) :
    prvIdx p b (prvOf p b r) = r := by
  have hpb := preBridge_eq p b
  have hps : prvSize p b = preBridge p b + 4 + 16 := rfl
  unfold prvOf
  split_ifs with h1 h2 h3 h4 h5 h6
  · exact store_idx_of p r h1
  · change nStore p + rank1 (unrank1 (r - nStore p) (northShear b)) (northShear b) = r
    rw [rank1_unrank1]
    omega
  · rw [term_idx_of p b _ h3]
    omega
  · change nStore p + northTop b + nTerm p + rank2 (unrank2 (r - nStore p - northTop b - nTerm p)
      (returnBridgeHole p b) (returnShearHole p b)) (returnBridgeHole p b) (returnShearHole p b) = r
    rw [rank2_unrank2]
    omega
  · change preBridge p b + 2 * ((r - preBridge p b) / 2 % 2) + bit (decide ((r - preBridge p b)
    % 2 = 1)) = r
    rw [bit_decide ((r - preBridge p b) % 2) (Nat.mod_lt _ (by decide))]
    omega
  · change preBridge p b + 4 + (r - preBridge p b - 4) = r
    omega
  · change preBridge p b + 12 + (r - preBridge p b - 12) = r
    omega

theorem route_idx_of (r : ℕ) (hr : r < 224) : routeIdx (routeOf r) = r := by
  rcases route_cases r with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | h | h | h | h | h | h
  · rw [routeOf_tail r h]
    rfl
  · rw [routeOf_west r h1 h2]
    change 12 + (r - 12) = r
    omega
  · rw [routeOf_lowerT r h1 h2]
    change 41 + rank2 (unrank2 (r - 41) 10 35) 10 35 = r
    rw [rank2_unrank2]
    omega
  · rw [routeOf_lowerF r h1 h2]
    change 85 + rank2 (unrank2 (r - 85) 10 35) 10 35 = r
    rw [rank2_unrank2]
    omega
  · rw [routeOf_head r h1 h2]
    change 129 + rank1 (unrank1 (r - 129) 11) 11 = r
    rw [rank1_unrank1]
    omega
  · rw [routeOf_shLT10 r h1 h2]
    change 178 + (r - 178) = r
    omega
  · rw [routeOf_shLT35 r h1 h2]
    change 186 + (r - 186) = r
    omega
  · rw [routeOf_shLF10 r h1 h2]
    change 194 + (r - 194) = r
    omega
  · rw [routeOf_shLF35 r h1 h2]
    change 202 + (r - 202) = r
    omega
  · rw [routeOf_shH r h1 h2]
    change 210 + (r - 210) = r
    omega
  · rw [routeOf_218 r h]
    change 218 = r
    omega
  · rw [routeOf_219 r h]
    change 219 = r
    omega
  · rw [routeOf_220 r h]
    change 220 = r
    omega
  · rw [routeOf_221 r h]
    change 221 = r
    omega
  · rw [routeOf_222 r h]
    change 222 = r
    omega
  · rw [routeOf_westIn r h]
    change 223 = r
    omega

theorem enc0_decP (p : Parity) (r : ℕ) (hr : r < sizeP p) : enc0 (decP p r) = baseP p + r := by
  have e1 : prvOff p false = rdrSize p := rfl
  have e2 : prvOff p true = rdrSize p + prvSize p false := rfl
  have e3 : routeOff p = rdrSize p + prvSize p false + prvSize p true := rfl
  have hs := sizeP_eq p
  unfold decP
  split_ifs with h1 h2 h3
  · change baseP p + rdrIdx p (rdrOf p r) = baseP p + r
    rw [rdr_idx_of p r h1]
  · change baseP p + (prvOff p false + prvIdx p false (prvOf p false (r - prvOff p false))) =
    baseP p + r
    rw [prv_idx_of p false (r - prvOff p false) (by omega)]
    omega
  · change baseP p + (prvOff p true + prvIdx p true (prvOf p true (r - prvOff p true))) = baseP
      p + r
    rw [prv_idx_of p true (r - prvOff p true) (by omega)]
    omega
  · change baseP p + (routeOff p + routeIdx (routeOf (r - routeOff p))) = baseP p + r
    rw [route_idx_of (r - routeOff p) (by omega)]
    omega

/-- **Every code below `876` encodes back to itself.** -/
theorem enc0_dec0 (n : ℕ) (hn : n < 876) : enc0 (dec0 n) = n := by
  unfold dec0
  split_ifs with h
  · rw [enc0_decP .even n h]
    change 0 + n = n
    omega
  · rw [enc0_decP .odd (n - 433) (by change n - 433 < 443; omega)]
    change 433 + (n - 433) = n
    omega

end Tile.Construction.Passes.Fup.G4Codec



end

-- source: Tile.Construction.Passes.Fup.G4Spell
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4Spell

open Tile.Construction.Passes.Lift.Lift1J (Parity LL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Fup.TemplateTables (FLab idS)

open Tile.Construction.Passes.Fup.TypedFamily (FupLab)

open Tile.Construction.Passes.Fup.G4Codec

open Tile.Construction.Passes.Fup.G4SpellInj (Fam toLab tailT spellFam spellFam_injective)

open Tile.Construction.Passes.Fan.SpellInj (Apart apart_ne)

theorem enc_dec (c : ℕ) (hc : c < 7888) : enc (dec c) = c := by
  unfold dec
  split_ifs
  · show 876 * (c / 876) + enc0 (dec0 (c % 876)) = c
    rw [enc0_dec0 _ (Nat.mod_lt _ (by decide))]
    omega
  · show 7884 + parityBit .even = c
    simp only [parityBit]
    omega
  · show 7884 + parityBit .odd = c
    simp only [parityBit]
    omega
  · show 7886 + parityBit .even = c
    simp only [parityBit]
    omega
  · show 7886 + parityBit .odd = c
    simp only [parityBit]
    omega

theorem fixOf_fam (j : Fin 9) (p : Parity) (k : ℕ) :
    ∃ f, toLab f = .pass j (.inl (.rdr p idS (fixOf k))) := by
  unfold fixOf
  split <;> ((
                first
                    | exact ⟨.lo _ _ _, rfl⟩
                    | exact ⟨.ln _ _ _, rfl⟩
                    | exact ⟨.bi _ _, rfl⟩
                    | exact ⟨.cp _ _, rfl⟩
                    | exact ⟨.branch _ _ _, rfl⟩
                    | exact ⟨.q _ _ _, rfl⟩
                    | exact ⟨.d _ _ _, rfl⟩
                    | exact ⟨.sa _ _ _, rfl⟩
                    | exact ⟨.gIn _ _, rfl⟩
                    | exact ⟨.gEdge _ _ _, rfl⟩
                    | exact ⟨.gFork _ _, rfl⟩
                    | exact ⟨.reset _ _, rfl⟩
                    | exact ⟨.store _ _ _ _, rfl⟩
                    | exact ⟨.np _ _ _ _, rfl⟩
                    | exact ⟨.jog _ _ _ _, rfl⟩
                    | exact ⟨.drop _ _ _ _, rfl⟩
                    | exact ⟨.rep _ _ _ _, rfl⟩
                    | exact ⟨.ret _ _ _ _, rfl⟩
                    | exact ⟨.bridge _ _ _ _ _, rfl⟩
                    | exact ⟨.shNp _ _ _ _ _, rfl⟩
                    | exact ⟨.shRet _ _ _ _ _, rfl⟩
                    | exact ⟨.tEdge _ _ _, rfl⟩
                    | exact ⟨.tFork _ _, rfl⟩
                    | exact ⟨.lStart _ _ _, rfl⟩
                    | exact ⟨.lEdge _ _ _ _, rfl⟩
                    | exact ⟨.wIn _ _, rfl⟩
                    | exact ⟨.wEdge _ _ _, rfl⟩
                    | exact ⟨.wArr _ _, rfl⟩
                    | exact ⟨.uStart _ _, rfl⟩
                    | exact ⟨.hEdge _ _ _, rfl⟩
                    | exact ⟨.shLow _ _ _ _ _, rfl⟩
                    | exact ⟨.shHead _ _ _ _, rfl⟩
                    | exact ⟨.fanLn _, rfl⟩))

theorem rdrOf_fam (j : Fin 9) (p : Parity) (r : ℕ) :
    ∃ f, toLab f = .pass j (.inl (.rdr p idS (rdrOf p r))) := by
  unfold rdrOf
  split_ifs
  all_goals first
    | ((
          first
              | exact ⟨.lo _ _ _, rfl⟩
              | exact ⟨.ln _ _ _, rfl⟩
              | exact ⟨.bi _ _, rfl⟩
              | exact ⟨.cp _ _, rfl⟩
              | exact ⟨.branch _ _ _, rfl⟩
              | exact ⟨.q _ _ _, rfl⟩
              | exact ⟨.d _ _ _, rfl⟩
              | exact ⟨.sa _ _ _, rfl⟩
              | exact ⟨.gIn _ _, rfl⟩
              | exact ⟨.gEdge _ _ _, rfl⟩
              | exact ⟨.gFork _ _, rfl⟩
              | exact ⟨.reset _ _, rfl⟩
              | exact ⟨.store _ _ _ _, rfl⟩
              | exact ⟨.np _ _ _ _, rfl⟩
              | exact ⟨.jog _ _ _ _, rfl⟩
              | exact ⟨.drop _ _ _ _, rfl⟩
              | exact ⟨.rep _ _ _ _, rfl⟩
              | exact ⟨.ret _ _ _ _, rfl⟩
              | exact ⟨.bridge _ _ _ _ _, rfl⟩
              | exact ⟨.shNp _ _ _ _ _, rfl⟩
              | exact ⟨.shRet _ _ _ _ _, rfl⟩
              | exact ⟨.tEdge _ _ _, rfl⟩
              | exact ⟨.tFork _ _, rfl⟩
              | exact ⟨.lStart _ _ _, rfl⟩
              | exact ⟨.lEdge _ _ _ _, rfl⟩
              | exact ⟨.wIn _ _, rfl⟩
              | exact ⟨.wEdge _ _ _, rfl⟩
              | exact ⟨.wArr _ _, rfl⟩
              | exact ⟨.uStart _ _, rfl⟩
              | exact ⟨.hEdge _ _ _, rfl⟩
              | exact ⟨.shLow _ _ _ _ _, rfl⟩
              | exact ⟨.shHead _ _ _ _, rfl⟩
              | exact ⟨.fanLn _, rfl⟩))
    | exact fixOf_fam j p _

theorem prvOf_fam (j : Fin 9) (p : Parity) (b : Bool) (r : ℕ) :
    ∃ f, toLab f = .pass j (.inl (.prv p idS b (prvOf p b r))) := by
  unfold prvOf
  split_ifs
  all_goals first
    | ((
          first
              | exact ⟨.lo _ _ _, rfl⟩
              | exact ⟨.ln _ _ _, rfl⟩
              | exact ⟨.bi _ _, rfl⟩
              | exact ⟨.cp _ _, rfl⟩
              | exact ⟨.branch _ _ _, rfl⟩
              | exact ⟨.q _ _ _, rfl⟩
              | exact ⟨.d _ _ _, rfl⟩
              | exact ⟨.sa _ _ _, rfl⟩
              | exact ⟨.gIn _ _, rfl⟩
              | exact ⟨.gEdge _ _ _, rfl⟩
              | exact ⟨.gFork _ _, rfl⟩
              | exact ⟨.reset _ _, rfl⟩
              | exact ⟨.store _ _ _ _, rfl⟩
              | exact ⟨.np _ _ _ _, rfl⟩
              | exact ⟨.jog _ _ _ _, rfl⟩
              | exact ⟨.drop _ _ _ _, rfl⟩
              | exact ⟨.rep _ _ _ _, rfl⟩
              | exact ⟨.ret _ _ _ _, rfl⟩
              | exact ⟨.bridge _ _ _ _ _, rfl⟩
              | exact ⟨.shNp _ _ _ _ _, rfl⟩
              | exact ⟨.shRet _ _ _ _ _, rfl⟩
              | exact ⟨.tEdge _ _ _, rfl⟩
              | exact ⟨.tFork _ _, rfl⟩
              | exact ⟨.lStart _ _ _, rfl⟩
              | exact ⟨.lEdge _ _ _ _, rfl⟩
              | exact ⟨.wIn _ _, rfl⟩
              | exact ⟨.wEdge _ _ _, rfl⟩
              | exact ⟨.wArr _ _, rfl⟩
              | exact ⟨.uStart _ _, rfl⟩
              | exact ⟨.hEdge _ _ _, rfl⟩
              | exact ⟨.shLow _ _ _ _ _, rfl⟩
              | exact ⟨.shHead _ _ _ _, rfl⟩
              | exact ⟨.fanLn _, rfl⟩))
    | (cases p <;> dsimp only [termOf] <;> (try split_ifs) <;> ((
                                                                   first
                                                                       | exact ⟨.lo _ _ _, rfl⟩
                                                                       | exact ⟨.ln _ _ _, rfl⟩
                                                                       | exact ⟨.bi _ _, rfl⟩
                                                                       | exact ⟨.cp _ _, rfl⟩
                                                                       | exact ⟨.branch _ _ _, rfl⟩
                                                                       | exact ⟨.q _ _ _, rfl⟩
                                                                       | exact ⟨.d _ _ _, rfl⟩
                                                                       | exact ⟨.sa _ _ _, rfl⟩
                                                                       | exact ⟨.gIn _ _, rfl⟩
                                                                       | exact ⟨.gEdge _ _ _, rfl⟩
                                                                       | exact ⟨.gFork _ _, rfl⟩
                                                                       | exact ⟨.reset _ _, rfl⟩
                                                                       | exact ⟨.store _ _ _ _, rfl⟩
                                                                       | exact ⟨.np _ _ _ _, rfl⟩
                                                                       | exact ⟨.jog _ _ _ _, rfl⟩
                                                                       | exact ⟨.drop _ _ _ _, rfl⟩
                                                                       | exact ⟨.rep _ _ _ _, rfl⟩
                                                                       | exact ⟨.ret _ _ _ _, rfl⟩
                                                                       | exact ⟨.bridge _ _ _ _ _, rfl⟩
                                                                       | exact ⟨.shNp _ _ _ _ _, rfl⟩
                                                                       | exact ⟨.shRet _ _ _ _ _, rfl⟩
                                                                       | exact ⟨.tEdge _ _ _, rfl⟩
                                                                       | exact ⟨.tFork _ _, rfl⟩
                                                                       | exact ⟨.lStart _ _ _, rfl⟩
                                                                       | exact ⟨.lEdge _ _ _ _, rfl⟩
                                                                       | exact ⟨.wIn _ _, rfl⟩
                                                                       | exact ⟨.wEdge _ _ _, rfl⟩
                                                                       | exact ⟨.wArr _ _, rfl⟩
                                                                       | exact ⟨.uStart _ _, rfl⟩
                                                                       | exact ⟨.hEdge _ _ _, rfl⟩
                                                                       | exact ⟨.shLow _ _ _ _ _, rfl⟩
                                                                       | exact ⟨.shHead _ _ _ _, rfl⟩
                                                                       | exact ⟨.fanLn _, rfl⟩)))

theorem routeOf_fam (j : Fin 9) (p : Parity) (r : ℕ) :
    ∃ f, toLab f = .pass j (.inr (p, .D, routeOf r)) := by
  rcases route_cases r with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | h | h | h | h | h | h
  · rw [routeOf_tail r h]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_west r h1 h2]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_lowerT r h1 h2]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_lowerF r h1 h2]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_head r h1 h2]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_shLT10 r h1 h2]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_shLT35 r h1 h2]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_shLF10 r h1 h2]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_shLF35 r h1 h2]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_shH r h1 h2]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_218 r h]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_219 r h]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_220 r h]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_221 r h]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_222 r h]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_westIn r h]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))

theorem decP_fam (j : Fin 9) (p : Parity) (r : ℕ) : ∃ f, toLab f = .pass j (decP p r) := by
  unfold decP
  split_ifs
  all_goals first
    | exact rdrOf_fam j p _
    | exact prvOf_fam j p _ _
    | exact routeOf_fam j p _

theorem dec0_fam (j : Fin 9) (n : ℕ) : ∃ f, toLab f = .pass j (dec0 n) := by
  unfold dec0
  split_ifs
  all_goals exact decP_fam j _ _

/-- **Every code but FAN's two launch codes decodes to a family member.** -/
theorem dec_fam (c : ℕ) (hc : c < 7888) (h1 : c ≠ 7884) (h2 : c ≠ 7885) : ∃ f, toLab f = dec c := by
  unfold dec
  split_ifs
  all_goals first
    | exact dec0_fam _ _
    | (exfalso; omega)
    | ((
          first
              | exact ⟨.lo _ _ _, rfl⟩
              | exact ⟨.ln _ _ _, rfl⟩
              | exact ⟨.bi _ _, rfl⟩
              | exact ⟨.cp _ _, rfl⟩
              | exact ⟨.branch _ _ _, rfl⟩
              | exact ⟨.q _ _ _, rfl⟩
              | exact ⟨.d _ _ _, rfl⟩
              | exact ⟨.sa _ _ _, rfl⟩
              | exact ⟨.gIn _ _, rfl⟩
              | exact ⟨.gEdge _ _ _, rfl⟩
              | exact ⟨.gFork _ _, rfl⟩
              | exact ⟨.reset _ _, rfl⟩
              | exact ⟨.store _ _ _ _, rfl⟩
              | exact ⟨.np _ _ _ _, rfl⟩
              | exact ⟨.jog _ _ _ _, rfl⟩
              | exact ⟨.drop _ _ _ _, rfl⟩
              | exact ⟨.rep _ _ _ _, rfl⟩
              | exact ⟨.ret _ _ _ _, rfl⟩
              | exact ⟨.bridge _ _ _ _ _, rfl⟩
              | exact ⟨.shNp _ _ _ _ _, rfl⟩
              | exact ⟨.shRet _ _ _ _ _, rfl⟩
              | exact ⟨.tEdge _ _ _, rfl⟩
              | exact ⟨.tFork _ _, rfl⟩
              | exact ⟨.lStart _ _ _, rfl⟩
              | exact ⟨.lEdge _ _ _ _, rfl⟩
              | exact ⟨.wIn _ _, rfl⟩
              | exact ⟨.wEdge _ _ _, rfl⟩
              | exact ⟨.wArr _ _, rfl⟩
              | exact ⟨.uStart _ _, rfl⟩
              | exact ⟨.hEdge _ _ _, rfl⟩
              | exact ⟨.shLow _ _ _ _ _, rfl⟩
              | exact ⟨.shHead _ _ _ _, rfl⟩
              | exact ⟨.fanLn _, rfl⟩))

/-- **`tailG` is injective on the FUP codes** (G4-d through the decoder). -/
theorem tailG_inj (a b : Fin 7888) (ha1 : a.val ≠ 7884) (ha2 : a.val ≠ 7885) (hb1 : b.val ≠ 7884)
    (hb2 : b.val ≠ 7885) (h : tailG a = tailG b) : a = b := by
  obtain ⟨f, hf⟩ := dec_fam a.val a.isLt ha1 ha2
  obtain ⟨g, hg⟩ := dec_fam b.val b.isLt hb1 hb2
  unfold tailG at h
  rw [← hf, ← hg] at h
  have hfg : f = g := @spellFam_injective f g h
  subst hfg
  have hd : dec a.val = dec b.val := hf.symm.trans hg
  have he := congrArg enc hd
  rw [enc_dec _ a.isLt, enc_dec _ b.isLt] at he
  exact Fin.ext he

end Tile.Construction.Passes.Fup.G4Spell



end

-- source: Tile.Construction.Passes.Fup.Check
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Check

open Tile.ATAM Tile.Geometry

open Tile.Checker.IndexTree

open Tile.Construction.Passes.Fup.PieceGenerated (TileRow tileRows Label decodePort xm xp ym yp zm zp)

theorem mem_dirs : ∀ d : Direction 3, d ∈ dirs := by decide

theorem idx_lt : ∀ d : Direction 3, idx d < 6 := by decide

theorem idx_opposite : ∀ d : Direction 3, idx d.opposite = oppIdx (idx d) := by decide

theorem dirOf_idx : ∀ d : Direction 3, dirOf (idx d) = some d := by decide

theorem toPhysical_code (r : TileRow) (d : Direction 3) :
    r.toPhysical d = decodePort (code r d) := by
  simp only [TileRow.toPhysical, Tile.Construction.Passes.Fup.PieceGenerated.mk, code]
  split_ifs <;> rfl

theorem decodePort_some {n : Nat} {l : Label} (h : decodePort n = some l) : n = l.val + 1 := by
  cases n with
  | zero => cases h
  | succ n =>
    by_cases hn : n < 7888
    · simp only [decodePort, dif_pos hn, Option.some.injEq] at h
      subst h
      rfl
    · simp only [decodePort, dif_neg hn] at h
      cases h

theorem rowsOK_nth : ∀ (m : Nat) (rs : List TileRow) (n : Nat), rowsOK m rs n = true →
    ∀ k, k < m → rowOK (nth rs k blank) (n / 8 ^ k % 8) = true
  | 0, _, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | _ + 1, [], _, h, _, _ => by simp [rowsOK] at h
  | m + 1, r :: rs, n, h, k, hk => by
    simp only [rowsOK, Bool.and_eq_true] at h
    cases k with
    | zero => simpa [nth] using h.1
    | succ k =>
      have := rowsOK_nth m rs (n / 8) h.2 k (by omega)
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ'] at this
      simpa [nth] using this

/-- **(C1) at a row**: every row `k < 7884` has an input face, and every other nonblank face sets
its own bit in the mask of its label. -/
theorem out_mask (hc : fupCheck = true) (k : Nat) (hk : k < 7884) :
    ∃ p, predOf k = some p ∧ ∀ (d : Direction 3) (l : Label), rowTile k d = some l → d ≠ p →
      bit (maskOf l.val) (idx d) = true := by
  simp only [fupCheck, Bool.and_eq_true] at hc
  obtain ⟨hrows, -⟩ := hc
  have hr := rowsOK_nth 7884 tileRows predNat hrows k hk
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hr
  obtain ⟨hp6, hfaces⟩ := hr
  have hsome : ∃ p, dirOf ((predNat / 8 ^ k % 8)) = some p := by
    generalize (predNat / 8 ^ k % 8) = n at hp6 ⊢
    match n, hp6 with
    | 0, _ => exact ⟨_, rfl⟩
    | 1, _ => exact ⟨_, rfl⟩
    | 2, _ => exact ⟨_, rfl⟩
    | 3, _ => exact ⟨_, rfl⟩
    | 4, _ => exact ⟨_, rfl⟩
    | 5, _ => exact ⟨_, rfl⟩
    | n + 6, h => exact absurd h (by omega)
  obtain ⟨p, hp⟩ := hsome
  refine ⟨p, hp, ?_⟩
  intro d l hl hdp
  have hf := hfaces d (mem_dirs d)
  unfold rowTile at hl
  rw [toPhysical_code] at hl
  have hcode := decodePort_some hl
  have hip : idx d ≠ (predNat / 8 ^ k % 8) := by
    intro h
    apply hdp
    have := dirOf_idx d
    rw [h, hp] at this
    exact (Option.some.inj this).symm
  simp only [faceOK, hcode, Bool.or_eq_true, beq_iff_eq] at hf
  rcases hf with (h0 | h1) | h2
  · omega
  · exact absurd h1 hip
  · simpa using h2

/-- **(C2)**: no mask has two opposite bits. -/
theorem pair_free (hc : fupCheck = true) (c : Nat) (hc' : c < 7888) (g : Nat) (hg : g < 6) :
    ¬ (bit (maskOf c) g = true ∧ bit (maskOf c) (oppIdx g) = true) := by
  simp only [fupCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  have h := hc.2 c hc'
  simp only [pairFree, List.all_eq_true, List.mem_range] at h
  have h' := h g hg
  rintro ⟨h1, h2⟩
  rw [h1, h2] at h'
  exact absurd h' (by decide)

/-- **Soundness of `fupCheck`**: if row `k` carries label `l` on a non-input face `d` and row `k'`
carries `l` on `d.opposite`, then the input face of row `k'` is `d.opposite`. -/
theorem child_input (hc : fupCheck = true) {k k' : Nat} (hk : k < 7884) (hk' : k' < 7884)
    {p : Direction 3} (hp : predOf k = some p) {d : Direction 3} {l : Label}
    (hd : rowTile k d = some l) (hdp : d ≠ p) (hd' : rowTile k' d.opposite = some l) :
    predOf k' = some d.opposite := by
  obtain ⟨p0, hp0, hk0⟩ := out_mask hc k hk
  rw [hp] at hp0
  cases hp0
  have h1 := hk0 d l hd hdp
  obtain ⟨p', hp', hk1⟩ := out_mask hc k' hk'
  by_cases he : d.opposite = p'
  · rw [hp', he]
  · exfalso
    have h2 := hk1 d.opposite l hd' he
    rw [idx_opposite] at h2
    exact pair_free hc l.val l.isLt (idx d) (idx_lt d) ⟨h1, h2⟩

end Tile.Construction.Passes.Fup.Check



end

-- source: Tile.Construction.Passes.Fup.Restrict
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Restrict

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Fup.PieceGenerated (tileRows tileSet stockCount TileRow)

theorem fupFamily_eq : fupFamily = Tile.Construction.Family.Family.ofFinset fupRestricted := by
  unfold fupFamily
  rfl

end Tile.Construction.Passes.Fup.Restrict



end

-- source: Tile.Construction.Passes.Fup.String
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.String

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fup.G4Spell (tailG tailG_inj)

theorem fup_fan_ne (x y : String) :
    "c43-r1-FUP" ++ x ≠ "c43-r1-FAN" ++ y := by
  intro h
  have hchar := congrArg (fun s : String => s.toList[8]?) h
  simp [String.toList_append] at hchar

theorem fup_ne_fanEven (side : Fin 4) (x : String) :
    fupPrefix side ++ x ≠ fanEven side := by
  intro h
  exact fup_fan_ne (sideText side ++ ":" ++ x)
    (sideText side ++ ":north[north17[base,lo[e,e:kFAN" ++ sideText side ++ ".14,3]]]")
    (by simpa [fanEven, fanPrefix, fupPrefix, String.append_assoc] using h)

theorem fup_ne_fanOdd (side : Fin 4) (x : String) :
    fupPrefix side ++ x ≠ fanOdd side := by
  intro h
  exact fup_fan_ne (sideText side ++ ":" ++ x)
    (sideText side ++ ":north[north17[base,lo[o,o:kFAN" ++ sideText side ++ ".14,3]]]")
    (by simpa [fanOdd, fanPrefix, fupPrefix, String.append_assoc] using h)

theorem fanEven_ne_fanOdd (side : Fin 4) : fanEven side ≠ fanOdd side := by
  fin_cases side <;> decide

theorem labelName_injective (side : Fin 4) : Function.Injective (labelName side) := by
  intro i j h
  by_cases hie : i.val = 7884
  · by_cases hje : j.val = 7884
    · exact Fin.ext (hie.trans hje.symm)
    · by_cases hjo : j.val = 7885
      · have hf : fanEven side = fanOdd side := by
          simpa [labelName, hie, hje, hjo] using h
        exact False.elim ((fanEven_ne_fanOdd side) hf)
      · have hf : fanEven side = fupPrefix side ++ tailG j := by
          simpa [labelName, hie, hje, hjo] using h
        exact False.elim (fup_ne_fanEven side (tailG j) hf.symm)
  · by_cases hio : i.val = 7885
    · by_cases hje : j.val = 7884
      · have hf : fanOdd side = fanEven side := by
          simpa [labelName, hie, hio, hje] using h
        exact False.elim ((fanEven_ne_fanOdd side) hf.symm)
      · by_cases hjo : j.val = 7885
        · exact Fin.ext (hio.trans hjo.symm)
        · have hf : fanOdd side = fupPrefix side ++ tailG j := by
            simpa [labelName, hie, hio, hje, hjo] using h
          exact False.elim (fup_ne_fanOdd side (tailG j) hf.symm)
    · by_cases hje : j.val = 7884
      · have hf : fupPrefix side ++ tailG i = fanEven side := by
          simpa [labelName, hie, hio, hje] using h
        exact False.elim (fup_ne_fanEven side (tailG i) hf)
      · by_cases hjo : j.val = 7885
        · have hf : fupPrefix side ++ tailG i = fanOdd side := by
            simpa [labelName, hie, hio, hje, hjo] using h
          exact False.elim (fup_ne_fanOdd side (tailG i) hf)
        · have hf : tailG i = tailG j :=
            (String.append_right_inj (fupPrefix side)).mp
              (by simpa [labelName, hie, hio, hje, hjo] using h)
          exact tailG_inj i j hie hio hje hjo hf

end Tile.Construction.Passes.Fup.String



end

-- source: Tile.Construction.Passes.Fan.OpenFaces
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.OpenFaces

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Driver

/-- The first LU tile can expose a shared source label only on its occupied
back face, and then only in the header state. -/
theorem first_lu_shared_only_back
    (p : Parity) (s : State) (b : Bool)
    (e : Direction 3) (g : Label)
    (hface : ((fanDriver p).first s b).2 e = some g)
    (hshared : SharedStationLabel g) :
    s = .header ∧ e = zm := by
  by_cases he : e = zm
  · subst e
    simp [fanDriver, readerTile, zm, xp] at hface
    subst g
    cases s <;> simp [SharedStationLabel] at hshared ⊢
  · by_cases hx : e = xp
    · subst e
      simp [fanDriver, readerTile, zm, xp] at hface
      subst g
      simp [SharedStationLabel] at hshared
    · simp [fanDriver, readerTile, he, hx] at hface

/-- Across all eight reader roles, the only shared-label occurrence is the
header LU's back face. -/
theorem reader_shared_only_header_lu
    (p : Parity) (s : State) (b : Bool)
    (r : Role) (e : Direction 3) (g : Label)
    (hface : readerTile p s b r e = some g)
    (hshared : SharedStationLabel g) :
    r = .lu ∧ s = .header ∧ e = zm := by
  cases r with
  | lu =>
      have hfirst : ((fanDriver p).first s b).2 e = some g := by
        cases b <;> simpa [fanDriver, readerTile] using hface
      have h := first_lu_shared_only_back p s b e g hfirst hshared
      exact ⟨rfl,h.1,h.2⟩
  | ln =>
      simp [readerTile] at hface; split_ifs
          at hface <;> simp at hface <;> try subst g <;> simp_all [SharedStationLabel]
  | pb =>
      simp [readerTile] at hface; split_ifs
          at hface <;> simp at hface <;> try subst g <;> simp_all [SharedStationLabel]
  | bl =>
      simp [readerTile] at hface; split_ifs
          at hface <;> simp at hface <;> try subst g <;> simp_all [SharedStationLabel]
  | en =>
      simp [readerTile] at hface; split_ifs
          at hface <;> simp at hface <;> try subst g <;> simp_all [SharedStationLabel]
  | branch =>
      simp [readerTile] at hface; split_ifs
          at hface <;> simp at hface <;> try subst g <;> simp_all [SharedStationLabel]
  | branchBack => simp [readerTile] at hface; split_ifs
                      at hface <;> simp at hface <;> try subst g <;> simp_all [SharedStationLabel]
  | branchLow => simp [readerTile] at hface; split_ifs
                  at hface <;> simp at hface <;> try subst g <;> simp_all [SharedStationLabel]

/-- The reader prefix has a unique shared-label occurrence: its first LU
move in the header state, queried from the back. -/
theorem readerPiece_shared_only_first
    (p : Parity) (s : State) (b : Bool)
    (m : PhysicalMove 3 Label) (hm : m ∈ readerPiece p s b)
    (e : Direction 3) (g : Label)
    (hface : m.2 e = some g)
    (hshared : SharedStationLabel g) :
    s = .header ∧ m = (fanDriver p).first s b ∧ e = zm := by
  obtain ⟨r, _, hr⟩ := List.mem_map.mp hm
  have ht : readerTile p s b r e = some g := by
    rw [← congrArg Prod.snd hr] at hface
    exact hface
  obtain ⟨hrlu, hs, he⟩ := reader_shared_only_header_lu p s b r e g ht hshared
  subst r
  refine ⟨hs, ?_, he⟩
  rw [← hr]
  cases b <;> rfl

/-- The source FAN transition never returns to the header control state. -/
theorem nextState_ne_header (s : State) (b : Bool) :
    nextState s b ≠ .header := by
  cases s <;> cases b <;>
    simp [nextState, step] <;>
    split_ifs <;> simp_all

theorem guideTile_private
    (p : Parity) (s : State) (i : Fin 63)
    (e : Direction 3) (g : Label)
    (hface : guideTile p s i e = some g) : FanStationPrivate g := by
  intro hs
  simp [guideTile] at hface
  split_ifs at hface <;> try simp at hface <;> try subst g <;>
    simp_all [SharedStationLabel]

theorem excursionTile_private
    (p : Parity) (s : State) (b : Bool)
    (i : Fin (excursionPoints (output s b)).length)
    (e : Direction 3) (g : Label)
    (hface : excursionTile p s b i e = some g) : FanStationPrivate g := by
  intro hs
  simp [excursionTile] at hface
  split_ifs at hface <;> simp at hface <;> try subst g <;>
    simp_all [SharedStationLabel]

theorem forkTile_private
    (p : Parity) (s : State) (b : Bool)
    (e : Direction 3) (g : Label)
    (hface : forkTile p s b e = some g) : FanStationPrivate g := by
  intro hs
  simp [forkTile] at hface
  split_ifs at hface <;> simp at hface <;> try subst g <;>
    simp_all [SharedStationLabel, nextState_ne_header]

theorem guidePiece_private
    (p : Parity) (s : State) (m : PhysicalMove 3 Label)
    (hm : m ∈ guidePiece p s)
    (e : Direction 3) (g : Label)
    (hface : m.2 e = some g) : FanStationPrivate g := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
  have ht : guideTile p s i e = some g := by
    rw [← congrArg Prod.snd hi] at hface
    exact hface
  exact guideTile_private p s i e g ht

theorem excursionPiece_private
    (p : Parity) (s : State) (b : Bool) (m : PhysicalMove 3 Label)
    (hm : m ∈ excursionPiece p s b)
    (e : Direction 3) (g : Label)
    (hface : m.2 e = some g) : FanStationPrivate g := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
  have ht : excursionTile p s b i e = some g := by
    rw [← congrArg Prod.snd hi] at hface
    exact hface
  exact excursionTile_private p s b i e g ht

theorem tile2_private (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : FanStationPrivate g₁) (h₂ : FanStationPrivate g₂) :
    PrivateTile (tile2 d₁ g₁ d₂ g₂) := by
  intro e g hface
  simp [tile2] at hface
  split_ifs at hface <;> simp at hface <;> try subst g <;>
    assumption

theorem startTile_private (p : Parity) (s : State) (b : Bool) :
    PrivateTile (startTile p s b) := by
  cases p <;> exact tile2_private _ _ _ _ (by simp [FanStationPrivate, SharedStationLabel])
    (by simp [FanStationPrivate, SharedStationLabel])

theorem startSecondTile_private (p : Parity) (s : State) (b : Bool) :
    PrivateTile (startSecondTile p s b) := by
  exact tile2_private _ _ _ _ (by simp [FanStationPrivate, SharedStationLabel])
    (by simp [FanStationPrivate, SharedStationLabel])

theorem bridgeStartTile_private (p : Parity) (s : State) (b : Bool) :
    PrivateTile (bridgeStartTile p s b) := by
  exact tile2_private _ _ _ _ (by simp [FanStationPrivate, SharedStationLabel])
    (by simp [FanStationPrivate, SharedStationLabel])

theorem northCornerTile_private (p : Parity) (s : State) (b : Bool) :
    PrivateTile (northCornerTile p s b) := by
  exact tile2_private _ _ _ _ (by simp [FanStationPrivate, SharedStationLabel])
    (by simp [FanStationPrivate, SharedStationLabel])

theorem northRunTile_private (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    PrivateTile (northRunTile p s b i) := by
  exact tile2_private _ _ _ _ (by simp [FanStationPrivate, SharedStationLabel])
    (by simp [FanStationPrivate, SharedStationLabel])

theorem evenTerminal_private (p : Parity) (s : State) (b : Bool) :
    ∀ m ∈ evenTerminal p s b, PrivateTile m.2 := by
  intro m hm
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  all_goals apply tile2_private <;> simp [FanStationPrivate, SharedStationLabel]

theorem oddTerminal_private (p : Parity) (s : State) (b : Bool) :
    ∀ m ∈ oddTerminal p s b, PrivateTile m.2 := by
  intro m hm
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals apply tile2_private <;> simp [FanStationPrivate, SharedStationLabel]

theorem rawStorePiece_private (p : Parity) (s : State) (b : Bool) :
    ∀ m ∈ rawStorePiece p s b, PrivateTile m.2 := by
  cases p
  · simp [rawStorePiece, startTile_private, bridgeStartTile_private,
      northCornerTile_private]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact northRunTile_private false s b i
    · exact evenTerminal_private false s b (a, t) h
  · simp [rawStorePiece, startTile_private, startSecondTile_private,
      bridgeStartTile_private, northCornerTile_private]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact northRunTile_private true s b i
    · exact oddTerminal_private true s b (a, t) h

theorem storeBridge_private (p : Parity) (s : State) (b : Bool) :
    PrivateTile (storeBridge p s b).2 := by
  exact tile2_private _ _ _ _
    (by simp [FanStationPrivate, SharedStationLabel])
    (by simp [FanStationPrivate, SharedStationLabel])

theorem changedStoreTile_private (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : PrivateTile t) : PrivateTile (changedStoreTile p s b q t) := by
  intro e g hface
  simp only [changedStoreTile] at hface
  split_ifs at hface <;> try simp at hface <;> try subst g <;>
    try simp [FanStationPrivate, SharedStationLabel]
  exact ht e g hface

theorem nativeStorePiece_private (p : Parity) (s : State) (b : Bool)
    (m : PhysicalMove 3 Label) (hm : m ∈ nativeStorePiece p s b)
    (e : Direction 3) (g : Label) (hface : m.2 e = some g) :
    FanStationPrivate g := by
  simp only [nativeStorePiece] at hm
  obtain ⟨⟨q, t⟩, hraw, hpart⟩ := List.mem_flatMap.mp hm
  have ht : PrivateTile t := rawStorePiece_private p s b (q, t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (output s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact storeBridge_private p s b e g hface
    · have hf : changedStoreTile p s b q t e = some g := by
        simpa only [hbridge] using hface
      exact changedStoreTile_private p s b q t ht e g hf
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl
    exact changedStoreTile_private p s b q t ht e g hface

theorem returnTile_private (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    PrivateTile (returnTile p s b i) := by
  intro e g hface
  simp [returnTile] at hface
  split_ifs at hface <;> try simp at hface <;> try subst g <;>
    simp_all [FanStationPrivate, SharedStationLabel]

theorem changedReturnTile_private (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    PrivateTile (changedReturnTile p s b i) := by
  intro e g hface
  simp only [changedReturnTile] at hface
  split_ifs at hface <;> try simp at hface <;> try subst g <;>
    try simp [FanStationPrivate, SharedStationLabel]
  exact returnTile_private p s b i e g hface

theorem returnBridge_private (p : Parity) (s : State) (b : Bool) :
    PrivateTile (returnBridge p s b).2 := by
  exact tile2_private _ _ _ _
    (by simp [FanStationPrivate, SharedStationLabel])
    (by simp [FanStationPrivate, SharedStationLabel])

theorem nativeReturnPath_private (p : Parity) (s : State) (b : Bool) :
    ∀ m ∈ nativeReturnPath p s b, PrivateTile m.2 := by
  intro m hm
  simp only [nativeReturnPath] at hm
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hm
  by_cases hcross : crossesDown p (output s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact changedReturnTile_private p s b i
    · exact returnBridge_private p s b
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact changedReturnTile_private p s b i

theorem next_lo_private (p : Parity) (s : State) (b : Bool)
    (level : Nat) :
    FanStationPrivate (.north (.lo p (nextState s b) level)) := by
  intro hs
  have hn := nextState_ne_header s b
  cases hq : nextState s b <;>
    simp [SharedStationLabel, hq] at hs <;>
    exact hn hq

theorem evenLoTail_private (p : Parity) (s : State) (b : Bool) :
    ∀ m ∈ evenLoTail p s b, PrivateTile m.2 := by
  intro m hm
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  all_goals exact tile2_private _ _ _ _ (next_lo_private p s b _) (next_lo_private p s b _)

theorem oddLoTail_private (p : Parity) (s : State) (b : Bool) :
    ∀ m ∈ oddLoTail p s b, PrivateTile m.2 := by
  intro m hm
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  exact tile2_private _ _ _ _
    (next_lo_private p s b _) (next_lo_private p s b _)

theorem changedLoTile_private (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : PrivateTile t) : PrivateTile (changedLoTile p s b q t) := by
  intro e g hface
  simp only [changedLoTile] at hface
  split_ifs at hface <;> try simp at hface <;> try subst g <;>
    try simp [FanStationPrivate, SharedStationLabel]
  exact ht e g hface

theorem nativeReturnPiece_private (p : Parity) (s : State) (b : Bool)
    (m : PhysicalMove 3 Label) (hm : m ∈ nativeReturnPiece p s b)
    (e : Direction 3) (g : Label) (hface : m.2 e = some g) :
    FanStationPrivate g := by
  simp only [nativeReturnPiece, List.mem_append] at hm
  rcases hm with hpath | htail
  · exact nativeReturnPath_private p s b m hpath e g hface
  · obtain ⟨⟨q, t⟩, hraw, rfl⟩ := List.mem_map.mp htail
    have ht : PrivateTile t := by
      cases p
      · exact evenLoTail_private false s b (q, t) (by simpa using hraw)
      · exact oddLoTail_private true s b (q, t) (by simpa using hraw)
    exact changedLoTile_private p s b q t ht e g hface

/-- Every nonblank source station face is FAN-private, except the header LU
back face carrying the shared FUP entry label. -/
theorem station_face_private_or_entry
    (p : Parity) (s : State) (b : Bool)
    (m : PhysicalMove 3 Label) (hm : m ∈ stationPiece p s b)
    (e : Direction 3) (g : Label) (hface : m.2 e = some g) :
    FanStationPrivate g ∨
      (s = .header ∧ m = (fanDriver p).first s b ∧ e = zm ∧
        g = .north (.lo p .header 3)) := by
  unfold stationPiece at hm
  rcases List.mem_append.mp hm with hfront | hfork
  · rcases List.mem_append.mp hfront with hnative | hguide
    · unfold nativeStationPiece at hnative
      rcases List.mem_append.mp hnative with hfront | hreturn
      · rcases List.mem_append.mp hfront with hfront | hexcursion
        · rcases List.mem_append.mp hfront with hreader | hstore
          · by_cases hp : FanStationPrivate g
            · exact Or.inl hp
            · have hs : SharedStationLabel g := not_not.mp hp
              obtain ⟨hstate, hfirst, hback⟩ :=
                readerPiece_shared_only_first p s b m hreader e g hface hs
              right
              refine ⟨hstate, hfirst, hback, ?_⟩
              rw [hfirst, hstate, hback] at hface
              simpa [fanDriver, readerTile, zm, xp] using hface.symm
          · exact Or.inl (nativeStorePiece_private p s b m hstore e g hface)
        · exact Or.inl (excursionPiece_private p s b m hexcursion e g hface)
      · exact Or.inl (nativeReturnPiece_private p s b m hreturn e g hface)
    · exact Or.inl (guidePiece_private p (nextState s b) m hguide e g hface)
  · have hm' : m = (pos 31 1 0, forkTile p s b) :=
      List.mem_singleton.mp hfork
    subst m
    exact Or.inl (forkTile_private p s b e g hface)

end Tile.Construction.Passes.Fan.OpenFaces



end

-- source: Tile.Construction.Labels.LabelOwnershipCBP
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipCBP

open Tile.ATAM Tile.Geometry

theorem station_sound (side : Fin 4) :
    (Tile.Construction.Family.Select.stationStringFamily side).FaceLabelsIn
        (stationAllows side) := by
  intro i e s h
  change ((Tile.Construction.Passes.Cbp.Elbow.cbp side).gen i e).map
    (Tile.Construction.Family.SelectSpelling.spell side) = some s at h
  obtain ⟨l, hl, hs⟩ := Option.map_eq_some_iff.mp h
  exact ⟨i, l, hl, hs⟩

theorem native_sound (side : Fin 4) :
    (Tile.Construction.Family.Select.stringFamily side).FaceLabelsIn (nativeAllows side) := by
  intro i e s h
  cases i with
  | inl i => exact Or.inl (station_sound side i e s h)
  | inr i =>
    exact Or.inr
      (Tile.Construction.Family.SelectKeyedRoute.stringFamily_faceLabelsIn side i e s h)

theorem frame_sound (side : Fin 4) :
    (Tile.Construction.Family.Select.physicalFamily side).FaceLabelsIn (allows side) := by
  intro i e l h
  change ((Tile.Construction.Family.Select.stringFamily side).gen i
    ((Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          side).val)).symm e)).map
        (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
            side)) = some l at h
  obtain ⟨s, hs, hl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨s, native_sound side i _ s hs, hl⟩

theorem installed_sound (side : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.cbp side)).FaceLabelsIn
      (allows side) := by
  change (Tile.Construction.Family.Select.physicalFamily side).FaceLabelsIn (allows side)
  exact frame_sound side

end Tile.Construction.Labels.LabelOwnershipCBP



end

-- source: Tile.Construction.Seed.ForeignLabelCensusHard
section

set_option autoImplicit false

namespace Tile.Construction.Seed.RootedNative

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

section Replace

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

theorem slice_concat' (s : Slice) (a b c : s.Pos) (hab : a ≤ b) (hbc : b ≤ c) :
    (s.slice a b hab).copy ++ (s.slice b c hbc).copy =
      (s.slice a c (Std.le_trans hab hbc)).copy := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append, Slice.toByteArray_copy_slice]
  exact (ByteArray.extract_eq_extract_append_extract b.offset.byteIdx hab hbc).symm

/-- Along any valid search certificate from `pos`, if no match starts in
`[pos, bound)`, the rendered output begins with the untouched slice
`[pos, bound)`; if moreover a match starts at `bound`, the replacement
follows immediately. -/
theorem output_prefix (pat r : String) (hp : pat ≠ "")
    (s : Slice) (pos bound : s.Pos) (xs : List (SearchStep s))
    (hv : IsValidSearchFrom pat pos xs) (hb : pos ≤ bound)
    (hn : ∀ q, pos ≤ q → q < bound → ¬ MatchesAt pat q) :
    (∃ tail, output r xs = (s.slice pos bound hb).copy ++ tail) ∧
    (MatchesAt pat bound → ∃ tail, output r xs = (s.slice pos bound hb).copy ++ (r ++ tail)) := by
  letI := ForwardStringSearcher.strictPatternModel hp
  induction hv with
  | endPos =>
    have he : bound = s.endPos := Std.le_antisymm (Slice.Pos.le_endPos _) hb
    subst bound
    refine ⟨⟨"", by simp [output]⟩, fun hm => ?_⟩
    obtain ⟨e, he⟩ := hm.exists_isLongestMatchAt
    exact False.elim (Std.not_lt_of_ge e.le_endPos he.lt)
  | @matched xs a b hab hv ih =>
    have he : a = bound := by
      by_contra he
      exact hn a (Std.le_refl _) (by grind) hab.matchesAt
    subst bound
    refine ⟨⟨r ++ output r xs, by simp [output, chunk]⟩,
      fun _ => ⟨output r xs, by simp [output, chunk]⟩⟩
  | @mismatched xs a b hab hnom hv ih =>
    by_cases hbb : b ≤ bound
    · obtain ⟨⟨tail, ht⟩, hm⟩ :=
        ih hbb (fun q hq hqb => hn q (Std.le_trans (Std.le_of_lt hab) hq) hqb)
      have hsplit : (s.slice! a b).copy = (s.slice a b (Std.le_of_lt hab)).copy := by
        rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab)]
      refine ⟨⟨tail, ?_⟩, fun hmb => ?_⟩
      · simp only [output, List.map_cons, List.foldr_cons, chunk] at ht ⊢
        rw [ht, hsplit, ← String.append_assoc, slice_concat']
      · obtain ⟨tail', ht'⟩ := hm hmb
        refine ⟨tail', ?_⟩
        simp only [output, List.map_cons, List.foldr_cons, chunk] at ht' ⊢
        rw [ht', hsplit, ← String.append_assoc, slice_concat']
    · have hlt : bound < b := by grind
      refine ⟨⟨(s.slice bound b (Std.le_of_lt hlt)).copy ++ output r xs, ?_⟩,
        fun hmb => False.elim (hnom bound hb hlt hmb)⟩
      simp only [output, List.map_cons, List.foldr_cons, chunk]
      rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab), ← String.append_assoc,
        slice_concat']

/-- **Stem kept.** If no occurrence of `pat` can start inside `p`, every
replacement of `pat` keeps `p` as a prefix. -/
theorem replace_keep (p tail pat r : String) (hpat : pat ≠ "") (hn : NoStartIn p pat) :
    ∃ tail', (p ++ tail).replace pat r = p ++ tail' := by
  let s := (p ++ tail).toSlice
  have he : s.copy = p ++ tail := String.copy_toSlice
  let bound := Slice.Pos.ofEqAppend he
  have hno : ∀ q : s.Pos, s.startPos ≤ q → q < bound → ¬ MatchesAt pat q := by
    intro q _ hq hm
    have hbo : bound.offset = p.rawEndPos := (Slice.Pos.splits_ofEqAppend he).offset_eq_rawEndPos
    have hqi : q.offset.byteIdx < p.toByteArray.size := by
      have h1 := Slice.Pos.lt_iff.mp hq
      rw [hbo] at h1
      simpa [String.Pos.Raw.lt_iff, String.size_toByteArray] using h1
    obtain ⟨_, hb⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hm
    obtain ⟨k, hk, hqk, hne⟩ := hn _ hqi
    have hz := hb k hk
    have key : s.copy.toByteArray = p.toByteArray ++ tail.toByteArray := by
      rw [he, String.toByteArray_append]
    apply hne
    rw [getElem?_pos p.toByteArray _ hqk, getElem?_pos pat.toByteArray _ hk, hz]
    congr 1
    simp only [key]
    rw [ByteArray.getElem_append_left hqk]
  have hv := (ForwardStringSearcher.lawfulToForwardSearcherModel hpat).isValidSearchFrom_toList s
  obtain ⟨⟨rest, hr⟩, _⟩ := output_prefix pat r hpat s s.startPos bound _ hv
    (Slice.Pos.startPos_le _) hno
  refine ⟨rest, ?_⟩
  rw [replace_of_certificate _ pat r hpat _ hv, hr, Slice.slice_startPos,
    (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq]

/-- **Stem hit.** If no occurrence of `pat` can start inside `p` and `pat`
follows `p`, the replacement renders exactly `p ++ r` before an unknown
remainder. -/
theorem replace_hit (p tail pat r : String) (hpat : pat ≠ "") (hn : NoStartIn p pat) :
    ∃ tail', (p ++ (pat ++ tail)).replace pat r = p ++ (r ++ tail') := by
  let s := (p ++ (pat ++ tail)).toSlice
  have he : s.copy = p ++ (pat ++ tail) := String.copy_toSlice
  let bound := Slice.Pos.ofEqAppend he
  have he' : s.copy = (p ++ pat) ++ tail := he.trans (String.append_assoc ..).symm
  let finish := Slice.Pos.ofEqAppend he'
  have hbf : bound ≤ finish := by
    have hbo : bound.offset = p.rawEndPos := (Slice.Pos.splits_ofEqAppend he).offset_eq_rawEndPos
    have hfo : finish.offset = (p ++ pat).rawEndPos :=
        (Slice.Pos.splits_ofEqAppend he').offset_eq_rawEndPos
    rw [Slice.Pos.le_iff, hbo, hfo]
    simp [String.Pos.Raw.le_iff]
  have hm : IsLongestMatchAt pat bound finish := by
    apply (ForwardStringSearcher.isLongestMatchAt_iff_extract hpat).mpr
    have hsplit := Slice.Pos.splits_ofEqAppend he'
    have hsplit0 := Slice.Pos.splits_ofEqAppend he
    have hc : (s.slice bound finish hbf).copy = pat := by
      have hh := slice_concat' s s.startPos bound finish (Slice.Pos.startPos_le _) hbf
      rw [Slice.slice_startPos, Slice.slice_startPos, hsplit.copy_sliceTo_eq,
        hsplit0.copy_sliceTo_eq] at hh
      exact (String.append_right_inj p).mp hh
    simpa only [Slice.toByteArray_copy_slice] using congrArg String.toByteArray hc
  have hno : ∀ q : s.Pos, s.startPos ≤ q → q < bound → ¬ MatchesAt pat q := by
    intro q _ hq hmq
    have hbo : bound.offset = p.rawEndPos := (Slice.Pos.splits_ofEqAppend he).offset_eq_rawEndPos
    have hqi : q.offset.byteIdx < p.toByteArray.size := by
      have h1 := Slice.Pos.lt_iff.mp hq
      rw [hbo] at h1
      simpa [String.Pos.Raw.lt_iff, String.size_toByteArray] using h1
    obtain ⟨_, hb⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hmq
    obtain ⟨k, hk, hqk, hne⟩ := hn _ hqi
    have hz := hb k hk
    have key : s.copy.toByteArray = p.toByteArray ++ (pat ++ tail).toByteArray := by
      rw [he, String.toByteArray_append]
    apply hne
    rw [getElem?_pos p.toByteArray _ hqk, getElem?_pos pat.toByteArray _ hk, hz]
    congr 1
    simp only [key]
    rw [ByteArray.getElem_append_left hqk]
  have hv := (ForwardStringSearcher.lawfulToForwardSearcherModel hpat).isValidSearchFrom_toList s
  obtain ⟨_, hhit⟩ := output_prefix pat r hpat s s.startPos bound _ hv
    (Slice.Pos.startPos_le _) hno
  obtain ⟨rest, hr⟩ := hhit hm.matchesAt
  refine ⟨rest, ?_⟩
  rw [replace_of_certificate _ pat r hpat _ hv, hr, Slice.slice_startPos,
    (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq]

end Replace

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

end Fan

section CBP

open Tile.Construction.Family.SelectSpelling

/-- Filling a `{0}`/`{1}` placeholder keeps the `c43-r1-BF0:` stem. -/
theorem cbp_fill_pre (x arg needle : String) (hn : needle = "{0}" ∨ needle = "{1}")
    (hx : Pre "c43-r1-BF0:" x) : Pre "c43-r1-BF0:" (x.replace needle arg) := by
  obtain ⟨tail, rfl⟩ := hx
  rcases hn with rfl | rfl
  · exact replace_keep _ tail _ arg (by decide) (by decide)
  · exact replace_keep _ tail _ arg (by decide) (by decide)

end CBP

set_option linter.unusedSimpArgs false

namespace FLCTrv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

section TRV

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRV

section TRVStation

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvReader Tile.Construction.Travel.TrvStore Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide Tile.Construction.Travel.TrvStation

end TRVStation

section DLY

open Tile.Construction.Passes.Delay.Core

end DLY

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

section Generic

variable {P : String → Prop}

variable (hsh : ∀ g k, P (shearLabel g k))

include hsh

end Generic

end FLCLft

namespace FLCTdm

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

namespace TdmHard

end TdmHard

end FLCTdm

namespace FLCTdn

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core

namespace TdnStem

end TdnStem

end FLCTdn

section F

open Tile.Construction.Family.F0TaggedCore

end F

end Tile.Construction.Seed.RootedNative



end

-- source: Tile.Construction.Family.OwnedCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.ExemptWorld (OwnedX)

variable {La : Type} [DecidableEq La]

/-- A separating stem followed by anything is outside the namespace. -/
theorem not_headIn_of_sep {H : List String} {p rest : String} (hp : Sep p H) :
    ¬ HeadIn H (p ++ rest) := by
  rintro ⟨h, hh, hpre⟩
  obtain ⟨hD1, hD2⟩ := hp h hh
  rw [String.toList_append] at hpre
  have hp1 : p.toList <+: p.toList ++ rest.toList := List.prefix_append _ _
  rcases List.prefix_or_prefix_of_prefix hpre hp1 with h' | h'
  · exact hD2 h'
  · exact hD1 h'

end Tile.Construction.Family.OwnedCore



end

-- source: Tile.Construction.Family.CodebookPremisesProved
section

set_option autoImplicit false

namespace Tile.Construction.Family.CodebookPremisesProved

theorem cbpCodebookNamespaced : Tile.Construction.Seed.RootedNative.CBPCodebookNamespaced :=
  Tile.Construction.Passes.Cbp.DescriptorFacts.cbpCodebookNamespaced

end Tile.Construction.Family.CodebookPremisesProved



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

-- source: Tile.Construction.Passes.Fan.Links
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Links

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Checker.FiniteSingletonTrace (PhysicalTile PhysicalMove RouteOK LocalStepOK SingletonRow translateMove indexedIncoming)

open Tile.Construction.Passes.Fan.Core (Label Parity Bay State)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove stationOrigin)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece fanTile fupTile)

open Tile.Construction.Passes.Fup.Links (Ch PathTo Seam placed phi rawAt RLink)

attribute [local irreducible] Tile.Construction.Passes.Fan.J.refFanS
    Tile.Construction.Passes.Fan.Route.headPoints
  Tile.Construction.Passes.Fan.StructuralCanonicalInventory.canonicalFanFamily
  Tile.Checker.FiniteSingletonTrace.canonicalIndex
  Tile.Construction.Passes.Fan.Route.segmentPiece
      Tile.Construction.Passes.Fan.LowerWestRoute.lowerWestRoute

end Tile.Construction.Passes.Fan.Links

namespace Tile.Construction.Passes.Fan.Links.HeaderLabel

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Checker.FiniteSingletonTrace (PhysicalTile PhysicalMove RouteOK LocalStepOK SingletonRow translateMove indexedIncoming)

open Tile.Construction.Passes.Fan.Core (Label Parity Bay State)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove stationOrigin)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece fanTile fupTile)

open Tile.Construction.Passes.Fup.Links (Ch PathTo Seam placed phi rawAt RLink)

attribute [local irreducible] Tile.Construction.Passes.Fan.J.refFanS
    Tile.Construction.Passes.Fan.Route.headPoints
  Tile.Construction.Passes.Fan.StructuralCanonicalInventory.canonicalFanFamily
  Tile.Checker.FiniteSingletonTrace.canonicalIndex
  Tile.Construction.Passes.Fan.Route.segmentPiece
      Tile.Construction.Passes.Fan.LowerWestRoute.lowerWestRoute

open Tile.Construction.Passes.Fan.Spelling

open Tile.Construction.Labels.StringReplaceCertificate

open _root_.String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

theorem spell_header (q : Bool) :
    spell (.north (.lo q .header 3)) = headerText q := by
  cases q <;> decide +kernel

/-- `FAN0` occurs twice (outer namespace and `kFAN0.14`); a replacement certificate records
both occurrences and the three rejected intervals. -/
theorem fan0_replace (q : Bool) (side : Fin 4) :
    (headerText q).replace "FAN0" ("FAN" ++ toString side.val) = sideHeader side q := by
  let s := headerText q
  let a : s.toSlice.Pos := s.toSlice.pos ⟨7⟩ (by cases q <;> decide)
  let b : s.toSlice.Pos := s.toSlice.pos ⟨11⟩ (by cases q <;> decide)
  let c : s.toSlice.Pos := s.toSlice.pos ⟨39⟩ (by cases q <;> decide)
  let d : s.toSlice.Pos := s.toSlice.pos ⟨43⟩ (by cases q <;> decide)
  have hpre : NoMatchRange s "FAN0" 0 a.offset.byteIdx := by
    cases q <;> decide +kernel
  have hmid : NoMatchRange s "FAN0" b.offset.byteIdx c.offset.byteIdx := by
    cases q <;> decide +kernel
  have hsuf : NoMatchRange s "FAN0" d.offset.byteIdx s.utf8ByteSize := by
    cases q <;> decide +kernel
  have hm1 : s.toByteArray.extract a.offset.byteIdx b.offset.byteIdx = "FAN0".toByteArray := by
    cases q <;> decide +kernel
  have hm2 : s.toByteArray.extract c.offset.byteIdx d.offset.byteIdx = "FAN0".toByteArray := by
    cases q <;> decide +kernel
  have valid : IsValidSearchFrom "FAN0" s.toSlice.startPos
      [.rejected s.toSlice.startPos a, .matched a b,
       .rejected b c, .matched c d,
       .rejected d s.toSlice.endPos] := by
    apply IsValidSearchFrom.mismatched (by cases q <;> decide)
    · intro x _ hx
      exact noMatchRange_sound s "FAN0" (by decide)
        0 a.offset.byteIdx hpre x (Nat.zero_le _)
        (by simpa [Slice.Pos.lt_iff, Pos.Raw.lt_iff] using hx)
    · apply IsValidSearchFrom.matched
      · exact (ForwardStringSearcher.isLongestMatchAt_iff_extract
          (by decide)).mpr (by simpa using hm1)
      · apply IsValidSearchFrom.mismatched (by cases q <;> decide)
        · intro x hx hy
          exact noMatchRange_sound s "FAN0" (by decide)
            b.offset.byteIdx c.offset.byteIdx hmid x
            (by simpa [Slice.Pos.le_iff, Pos.Raw.le_iff] using hx)
            (by simpa [Slice.Pos.lt_iff, Pos.Raw.lt_iff] using hy)
        · apply IsValidSearchFrom.matched
          · exact (ForwardStringSearcher.isLongestMatchAt_iff_extract
              (by decide)).mpr (by simpa using hm2)
          · apply IsValidSearchFrom.mismatched (by cases q <;> decide)
            · intro x hx hy
              exact noMatchRange_sound s "FAN0" (by decide)
                d.offset.byteIdx s.utf8ByteSize hsuf x
                (by simpa [Slice.Pos.le_iff, Pos.Raw.le_iff] using hx)
                (by simpa [Slice.Pos.lt_iff, Pos.Raw.lt_iff] using hy)
            · exact .endPos
  change s.replace "FAN0" ("FAN" ++ toString side.val) = _
  rw [replace_of_certificate s "FAN0" ("FAN" ++ toString side.val) (by decide) _ valid]
  fin_cases side <;> cases q <;> decide +kernel

theorem no_bf0 (side : Fin 4) (q : Bool) (r : String) :
    (sideHeader side q).replace "BF0" r = sideHeader side q := by
  apply replace_of_noMatch _ _ _ (by decide)
  · fin_cases side <;> cases q <;> decide
  · fin_cases side <;> cases q <;> decide +kernel

/-- **The FAN header port of every side is the FUP handoff label.** -/
theorem fan_header_label (side : Fin 4) (q : Bool) :
    Tile.Construction.Passes.Fan.String.labelName side (.north (.lo q .header 3)) =
      if q then Tile.Construction.Passes.Fup.String.fanOdd side else
                  Tile.Construction.Passes.Fup.String.fanEven side := by
  simp only [Tile.Construction.Passes.Fan.String.labelName,
      Tile.Construction.Passes.Fan.String.sideSpell, spell_header, fan0_replace, no_bf0]
  fin_cases side <;> cases q <;> decide +kernel

end Tile.Construction.Passes.Fan.Links.HeaderLabel

namespace Tile.Construction.Passes.Fan.Links

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Checker.FiniteSingletonTrace (PhysicalTile PhysicalMove RouteOK LocalStepOK SingletonRow translateMove indexedIncoming)

open Tile.Construction.Passes.Fan.Core (Label Parity Bay State)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove stationOrigin)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece fanTile fupTile)

open Tile.Construction.Passes.Fup.Links (Ch PathTo Seam placed phi rawAt RLink)

attribute [local irreducible] Tile.Construction.Passes.Fan.J.refFanS
    Tile.Construction.Passes.Fan.Route.headPoints
  Tile.Construction.Passes.Fan.StructuralCanonicalInventory.canonicalFanFamily
  Tile.Checker.FiniteSingletonTrace.canonicalIndex
  Tile.Construction.Passes.Fan.Route.segmentPiece
      Tile.Construction.Passes.Fan.LowerWestRoute.lowerWestRoute

section Root

variable (root : Root)

attribute [local irreducible] FCh

end Root

end Tile.Construction.Passes.Fan.Links

open Tile.Construction.Passes.Fan.Links in
#print axioms HeaderLabel.fan_header_label



end

-- source: Tile.Construction.Passes.Cbp.FupFace
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.FupFace

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.Select

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.FNs (HU)

open Tile.Construction.Seed.RootedNative (Pre cbp_fill_pre replace_hit replace_keep)

/-- The template branch of `Tile.Construction.Seed.RootedNative.cbp_native_class`: a code with an
existing template spells in the `c43-r1-BF0:` namespace. -/
theorem template_pre (odd : Bool) (l : Label)
    (hlt : l.1 < (if odd then oddTemplates else evenTemplates).size) (x : String)
    (h : nativeSpell? odd l = some x) : Pre "c43-r1-BF0:" x := by
  have htpl : (if odd then oddTemplates else evenTemplates)[l.1]? =
      some ((if odd then oddTemplates else evenTemplates)[l.1]'hlt) :=
    Array.getElem?_eq_getElem hlt
  generalize (if odd then oddTemplates else evenTemplates)[l.1]'hlt = t at htpl
  obtain ⟨arity, keyMode, template⟩ := t
  have ht := Tile.Construction.Family.CodebookPremisesProved.cbpCodebookNamespaced.1 odd l.1
      (arity, keyMode, template) htpl
  simp only [nativeSpell?, htpl] at h
  generalize (if keyMode then keyNames else stationNames) = names at h
  split at h
  · simp only [Option.pure_def, Option.some.injEq] at h
    subst x
    exact ht
  · obtain ⟨arg, _, hx⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.pure_def, Option.some.injEq] at hx
    subst x
    exact cbp_fill_pre template arg "{0}" (Or.inl rfl) ht
  · obtain ⟨arg, _, hx⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨arg', _, hy⟩ := Option.bind_eq_some_iff.mp hx
    simp only [Option.pure_def, Option.some.injEq] at hy
    subst x
    exact cbp_fill_pre _ arg' "{1}" (Or.inr rfl) (cbp_fill_pre template arg "{0}" (Or.inl rfl) ht)
  · contradiction

theorem sideSpell_bf (d : Fin 4) (t : String) :
    ∃ r, sideSpell d ("c43-r1-BF0:" ++ t) = "c43-r1-B" ++ r := by
  unfold sideSpell
  have h0 : "c43-r1-BF0:" ++ t = "c43-r1-" ++ ("BF0" ++ (":" ++ t)) := by
    simp only [← String.append_assoc]; rfl
  rw [h0]
  obtain ⟨t1, h1⟩ := replace_hit "c43-r1-" (":" ++ t) "BF0" ("BF" ++ toString d.val)
    (by decide) (by decide)
  rw [h1]
  have h1' : "c43-r1-" ++ ("BF" ++ toString d.val ++ t1) =
      "c43-r1-B" ++ ("F" ++ toString d.val ++ t1) := by
    simp only [← String.append_assoc]; rfl
  rw [h1']
  exact replace_keep "c43-r1-B" ("F" ++ toString d.val ++ t1) "FUP0"
    ("FUP" ++ toString d.val) (by decide) (by decide)

theorem sideSpell_invalid (d : Fin 4) (n : Nat) :
    ∃ r, sideSpell d ("~CBP-invalid:" ++ toString n) = "~CBP-invalid:" ++ r := by
  unfold sideSpell
  obtain ⟨t1, h1⟩ := replace_keep "~CBP-invalid:" (toString n) "BF0" ("BF" ++ toString d.val)
    (by decide) (by decide)
  rw [h1]
  exact replace_keep "~CBP-invalid:" t1 "FUP0" ("FUP" ++ toString d.val) (by decide) (by decide)

/-- **A station label of CBP is not in the FUP namespace**, in any frame. -/
theorem station_not_hu (d : Fin 4) (i : (Tile.Construction.Passes.Cbp.Elbow.cbp d).Index)
    (e : Direction 3)
    (l : Bool × Label) (h : (Tile.Construction.Passes.Cbp.Elbow.cbp d).gen i e = some l)
        (j : Fin 4) :
    ¬ HeadIn HU (Tile.Construction.Frames.Frozen.label j (spell d l)) := by
  have hlt := station_class_lt d i e l h
  unfold spell Tile.Construction.Frames.Frozen.label
  cases hs : nativeSpell? l.1 l.2 with
  | none =>
    obtain ⟨r, hr⟩ := sideSpell_invalid d l.2.1
    simp only [Option.getD_none]
    rw [hr, String.append_assoc]
    exact not_headIn_of_sep (by decide)
  | some x =>
    obtain ⟨t, rfl⟩ := template_pre l.1 l.2 hlt x hs
    obtain ⟨r, hr⟩ := sideSpell_bf d t
    simp only [Option.getD_some]
    rw [hr, String.append_assoc]
    exact not_headIn_of_sep (by decide)

/-- A quarter turn about the `z` axis fixes `+z`. -/
theorem symm_zp : ∀ (j : Fin 4) (e : Direction 3),
    (Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm
        e = zp → e = zp := by
  decide

/-- **A route label of CBP in the FUP namespace is the `fup` launch on `+z`.** -/
theorem route_hu (side : Fin 4) (e : Direction 3) (s : String)
    (h : Tile.Construction.Family.SelectKeyedRoute.baseAllows side e s) (j : Fin 4)
    (hL : HeadIn HU (Tile.Construction.Frames.Frozen.label j s)) :
    e = zp ∧ ∃ parity, s = Tile.Construction.Family.SelectKeyedRoute.launchSpell side
        parity .fup := by
  have htoString : ∀ s : String, toString s = s := fun _ => rfl
  have hMergeBF : ("c43-r1-" : String) ++ "BF" = "c43-r1-BF" := by decide
  obtain ⟨parity, key, p, hpf, hl⟩ := h
  by_cases hp : p = Tile.Construction.Family.SelectKeyedRoute.Port.launch
  · subst hp
    have he : e = zp := hpf
    refine ⟨he, parity, ?_⟩
    cases key with
    | fup => exact hl.symm
    | align =>
      exfalso
      have hl' : s = "c43-r1-BF" ++
          (toString side.val ++ ":north[north17[base,lo[" ++
            Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ "," ++
            Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ ":kH.al,3]]]") := by
        rw [← hl]; unfold Tile.Construction.Family.SelectKeyedRoute.spell
          Tile.Construction.Family.SelectKeyedRoute.launchSpell
        simp only [htoString, ← String.append_assoc]
        rw [hMergeBF]
        simp [String.append_assoc]
      rw [hl', Tile.Construction.Frames.Frozen.label, String.append_assoc] at hL
      exact not_headIn_of_sep (by decide) hL
    | pace =>
      exfalso
      have hl' : s = "c43-r1-BF" ++
          (toString side.val ++ ":north[north17[base,lo[" ++
            Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ "," ++
            Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ ":kH.pa,3]]]") := by
        rw [← hl]; unfold Tile.Construction.Family.SelectKeyedRoute.spell
          Tile.Construction.Family.SelectKeyedRoute.launchSpell
        simp only [htoString, ← String.append_assoc]
        rw [hMergeBF]
        simp [String.append_assoc]
      rw [hl', Tile.Construction.Frames.Frozen.label, String.append_assoc] at hL
      exact not_headIn_of_sep (by decide) hL
    | bterm =>
      exfalso
      have hl' : s = "c43-r1-north[north17[base,lo[" ++
          (Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ "," ++
            Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ ":kLFT1.H,3]]]") := by
        rw [← hl]; unfold Tile.Construction.Family.SelectKeyedRoute.spell
          Tile.Construction.Family.SelectKeyedRoute.launchSpell
        simp [String.append_assoc, htoString]
      rw [hl', Tile.Construction.Frames.Frozen.label, String.append_assoc] at hL
      exact not_headIn_of_sep (by decide) hL
  · exfalso
    have hl' : s = "c43-r1-BF" ++
        (toString side.val ++ ":" ++ Tile.Construction.Family.SelectKeyedRoute.stem parity p ++
          "#" ++ Tile.Construction.Family.SelectKeyedRoute.keyName key) := by
      rw [← hl]
      cases p with
      | launch => exact absurd rfl hp
      | _ => unfold Tile.Construction.Family.SelectKeyedRoute.spell; simp
              [String.append_assoc, htoString]
    rw [hl', Tile.Construction.Frames.Frozen.label, String.append_assoc] at hL
    exact not_headIn_of_sep (by decide) hL

/-- **A CBP tile presents a FUP-namespace label only on `+z`, and only as the framed `kFUP.1`
route launch of its own side.** -/
theorem cbp_hu (side : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ (Inv.family (.cbp side)).stock) (e : Direction 3) (L : String)
    (h : t e = some L) (hL : HeadIn HU L) :
    e = zp ∧ ∃ parity, L = Tile.Construction.Frames.Frozen.label
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
      (Tile.Construction.Family.SelectKeyedRoute.launchSpell side parity .fup) := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  obtain ⟨s, hs, rfl⟩ := Tile.Construction.Labels.LabelOwnershipCBP.installed_sound side i e L h
  rcases hs with ⟨i', l, hl, rfl⟩ | hs
  · exact (station_not_hu side i' _ l hl _ hL).elim
  · obtain ⟨he, parity, rfl⟩ := route_hu side _ s hs _ hL
    exact ⟨symm_zp _ e he, parity, rfl⟩

end Tile.Construction.Passes.Cbp.FupFace



end

-- source: Tile.Construction.Passes.Fup.Contact
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Contact

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Passes.Fup.Check

open Tile.Construction.Family.FNs (HU HA)

open Tile.Construction.Passes.Fup.PieceGenerated (TileRow tileRows tileSet)

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Passes.Fup.PieceGenerated.tileRows

theorem fupTile_apply (s : Fin 4) (k : Nat) (e : Direction 3) :
    fupTile s k e = ((rowTile k ((R s).symm e)).map (Tile.Construction.Passes.Fup.String.labelName
        s)).map
      (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Fup.String.outerFrame
          s)) := by
  simp only [fupTile, R, Tile.Construction.Frames.Frozen.tile_apply, GlueLift.liftTile_apply]

theorem R_opposite : ∀ (s : Fin 4) (d : Direction 3), R s d.opposite = (R s d).opposite := by
  decide

theorem R_symm_zm : ∀ s : Fin 4, (R s).symm ⟨2, .negative⟩ = ⟨2, .negative⟩ := by decide

theorem nth_eq {α : Type} : ∀ (l : List α) (k : Nat) (a : α) (h : k < l.length),
    nth l k a = l[k]
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => rfl
  | _ :: xs, k + 1, a, h => nth_eq xs k a (by simpa using h)

/-- **Every tile of the installed FUP family of side `s` is `fupTile s k` for a row `k < 7884`.** -/
theorem mem_fup_stock (s : Fin 4) (u : PhysicalTile 3 String)
    (hu : u ∈ (r5Inventory.family (Fam.fup s)).stock) : ∃ k, k < 7884 ∧ u = fupTile s k := by
  change u ∈ (Tile.Construction.Passes.Fup.String.family s).stock at hu
  rw [Tile.Construction.Passes.Fup.String.family, Tile.Construction.Frames.Frozen.stock_family,
      Tile.Construction.Passes.Fup.String.sourceFamily, Tile.Construction.Family.Family.stock_map,
    Tile.Construction.Passes.Fup.Restrict.fupFamily_eq,
        Tile.Construction.Family.Family.stock_ofFinset] at hu
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨t0, ht0, rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨hset, hex⟩ := Finset.mem_sdiff.mp ht0
  have hset' : t0 ∈ (tileRows.map TileRow.toPhysical).toFinset := hset
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hset')
  obtain ⟨k, hk, hkr⟩ := List.mem_iff_getElem.mp hr
  have hlen : tileRows.length = 7886 := Tile.Construction.Passes.Fup.PieceGenerated.tileRows_length
  have hk7 : k < 7884 := by
    by_contra hge
    apply hex
    change r.toPhysical ∈ ((tileRows.drop 7884).map TileRow.toPhysical).toFinset
    refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨r, ?_, rfl⟩)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 7884 ≤ k)
    refine List.mem_iff_getElem.mpr ⟨m, by rw [List.length_drop, hlen]; omega, ?_⟩
    rw [List.getElem_drop]
    exact hkr
  refine ⟨k, hk7, ?_⟩
  unfold fupTile rowTile
  rw [nth_eq tileRows k blank hk, hkr]

theorem sideText_pos : ∀ s : Fin 4, 0 < (Tile.Construction.Passes.Fup.String.sideText
    s).toList.length := by decide

theorem sideText_head_inj : ∀ s s' : Fin 4,
    (Tile.Construction.Passes.Fup.String.sideText s).toList[0]? =
        (Tile.Construction.Passes.Fup.String.sideText s').toList[0]? → s = s' := by
  decide

/-- Every FUP label is a ten-character head, the side digit, and a tail. -/
theorem labelName_split (s : Fin 4) (c : Fin 7888) :
    ∃ H r, Tile.Construction.Passes.Fup.String.labelName s c = H ++
        (Tile.Construction.Passes.Fup.String.sideText s ++ r) ∧
      (H = "c43-r1-FUP" ∨ H = "c43-r1-FAN") := by
  unfold Tile.Construction.Passes.Fup.String.labelName Tile.Construction.Passes.Fup.String.fanEven
      Tile.Construction.Passes.Fup.String.fanOdd Tile.Construction.Passes.Fup.String.fanPrefix
    Tile.Construction.Passes.Fup.String.fupPrefix
  split_ifs
  · exact ⟨"c43-r1-FAN", ":" ++ ("north[north17[base,lo[e,e:kFAN" ++
      (Tile.Construction.Passes.Fup.String.sideText s ++ ".14,3]]]")), by
          simp only [String.append_assoc], Or.inr rfl⟩
  · exact ⟨"c43-r1-FAN", ":" ++ ("north[north17[base,lo[o,o:kFAN" ++
      (Tile.Construction.Passes.Fup.String.sideText s ++ ".14,3]]]")), by
          simp only [String.append_assoc], Or.inr rfl⟩
  · exact ⟨"c43-r1-FUP", ":" ++ Tile.Construction.Passes.Fup.G4Spell.tailG c, by
      simp only [String.append_assoc],
      Or.inl rfl⟩

/-- Position 10 of a framed FUP label is the side digit. -/
theorem char10 (H r x : String) (hH : H.toList.length = 10) (s : Fin 4) :
    (H ++ (Tile.Construction.Passes.Fup.String.sideText s ++ r) ++ x).toList[10]? =
        (Tile.Construction.Passes.Fup.String.sideText s).toList[0]? := by
  simp only [String.toList_append, List.append_assoc]
  rw [List.getElem?_append_right (by omega), hH, Nat.sub_self,
    List.getElem?_append_left (sideText_pos s)]

theorem head_len {H : String} (h : H = "c43-r1-FUP" ∨ H = "c43-r1-FAN") : H.toList.length = 10 := by
  rcases h with rfl | rfl <;> decide

/-- **Framed FUP labels determine side and label.** -/
theorem fupLabel_inj (s s' : Fin 4) (c c' : Fin 7888)
    (h : Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Fup.String.outerFrame s')
        (Tile.Construction.Passes.Fup.String.labelName s' c') =
      Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Fup.String.outerFrame s)
          (Tile.Construction.Passes.Fup.String.labelName s c)) :
    s' = s ∧ c' = c := by
  obtain ⟨H, r, hHr, hH⟩ := labelName_split s c
  obtain ⟨H', r', hHr', hH'⟩ := labelName_split s' c'
  have hs : s' = s := by
    have h10 := congrArg (fun x : String => x.toList[10]?) h
    simp only [Tile.Construction.Frames.Frozen.label, hHr, hHr'] at h10
    rw [char10 _ _ _ (head_len hH'), char10 _ _ _ (head_len hH)] at h10
    exact sideText_head_inj _ _ h10
  subst hs
  exact ⟨rfl, Tile.Construction.Passes.Fup.String.labelName_injective s'
      (Tile.Construction.Frames.Frozen.label_injective _ h)⟩

theorem labelName_hu (s : Fin 4) (c : Fin 7888) (hc : ¬ (c.val = 7884 ∨ c.val = 7885))
    (j : Fin 4) : HeadIn HU (Tile.Construction.Frames.Frozen.label j
        (Tile.Construction.Passes.Fup.String.labelName s c)) := by
  have hl : Tile.Construction.Passes.Fup.String.labelName s c = "c43-r1-FUP" ++
      (Tile.Construction.Passes.Fup.String.sideText s ++ ":" ++
      Tile.Construction.Passes.Fup.G4Spell.tailG c) := by
    unfold Tile.Construction.Passes.Fup.String.labelName
        Tile.Construction.Passes.Fup.String.fupPrefix
    rw [if_neg (fun h => hc (Or.inl h)), if_neg (fun h => hc (Or.inr h))]
    simp only [String.append_assoc]
  refine ⟨"c43-r1-FUP", List.Mem.head _, ?_⟩
  rw [Tile.Construction.Frames.Frozen.label, hl, String.append_assoc, String.toList_append]
  exact List.prefix_append _ _

theorem labelName_ha (s : Fin 4) (c : Fin 7888) (hc : c.val = 7884 ∨ c.val = 7885)
    (j : Fin 4) : HeadIn HA (Tile.Construction.Frames.Frozen.label j
        (Tile.Construction.Passes.Fup.String.labelName s c)) := by
  have hl : ∃ r, Tile.Construction.Passes.Fup.String.labelName s c = "c43-r1-FAN" ++ r := by
    unfold Tile.Construction.Passes.Fup.String.labelName Tile.Construction.Passes.Fup.String.fanEven
        Tile.Construction.Passes.Fup.String.fanOdd Tile.Construction.Passes.Fup.String.fanPrefix
    rcases hc with h | h
    · rw [if_pos h]
      exact ⟨Tile.Construction.Passes.Fup.String.sideText s ++
          (":" ++ ("north[north17[base,lo[e,e:kFAN" ++
        (Tile.Construction.Passes.Fup.String.sideText s ++ ".14,3]]]"))), by
            simp only [String.append_assoc]⟩
    · rw [if_neg (by omega), if_pos h]
      exact ⟨Tile.Construction.Passes.Fup.String.sideText s ++
          (":" ++ ("north[north17[base,lo[o,o:kFAN" ++
        (Tile.Construction.Passes.Fup.String.sideText s ++ ".14,3]]]"))), by
            simp only [String.append_assoc]⟩
  obtain ⟨r, hr⟩ := hl
  refine ⟨"c43-r1-FAN", List.Mem.head _, ?_⟩
  rw [Tile.Construction.Frames.Frozen.label, hr, String.append_assoc, String.toList_append]
  exact List.prefix_append _ _

theorem labelName_fan (s : Fin 4) (c : Fin 7888) (hc : c.val = 7884 ∨ c.val = 7885) :
    Tile.Construction.Passes.Fup.String.labelName s c =
        Tile.Construction.Passes.Fup.String.fanEven s ∨
        Tile.Construction.Passes.Fup.String.labelName s c =
        Tile.Construction.Passes.Fup.String.fanOdd s := by
  unfold Tile.Construction.Passes.Fup.String.labelName
  rcases hc with h | h
  · exact Or.inl (by rw [if_pos h])
  · exact Or.inr (by rw [if_neg (by omega), if_pos h])

/-- The two CBP `kFUP.1` launches are the FUP labels `434` (even route) and `3` (odd). -/
theorem launch_eq : ∀ side : Fin 4,
    Tile.Construction.Family.SelectKeyedRoute.launchSpell side false .fup =
        Tile.Construction.Passes.Fup.String.labelName side ⟨434, by decide⟩ ∧
      Tile.Construction.Family.SelectKeyedRoute.launchSpell side true .fup =
        Tile.Construction.Passes.Fup.String.labelName side ⟨3, by decide⟩ := by
  decide

theorem cbpFrame_eq : ∀ s : Fin 4, Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex s =
    Tile.Construction.Passes.Fup.String.outerFrame s := by
  decide

/-- The masks of the two `kFUP.1` labels have the `+z` bit. -/
theorem mask_4578 : bit (maskOf 3) 5 = true := by decide +kernel

theorem mask_4613 : bit (maskOf 434) 5 = true := by decide +kernel

theorem idx_zm : idx ⟨2, .negative⟩ = 4 := by decide

theorem oppIdx_4 : oppIdx 4 = 5 := by decide

attribute [local irreducible] E N starInventory

/-- A FUP partner of a non-input face is a FUP row on its own input face. -/
theorem fup_partner (hc : fupCheck = true) (s : Fin 4) (k : Nat) (hk : k < 7884)
    (p : Direction 3) (hp : predOf k = some p) (d : Direction 3) (hdp : d ≠ p) (c : Fin 7888)
    (hd : rowTile k d = some c) (s' : Fin 4) (tile : PhysicalTile 3 String)
    (hs' : tile ∈ (r5Inventory.family (Fam.fup s')).stock)
    (hT : tile (R s d).opposite =
      some (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Fup.String.outerFrame s)
          (Tile.Construction.Passes.Fup.String.labelName s c))) :
    ∃ k' q, k' < 7884 ∧ predOf k' = some q ∧ tile = fupTile s k' ∧ (R s d).opposite = R s q := by
  obtain ⟨k', hk', rfl⟩ := mem_fup_stock s' tile hs'
  rw [fupTile_apply] at hT
  obtain ⟨x, hx, hxl⟩ := Option.map_eq_some_iff.mp hT
  obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨hs, hcc⟩ := fupLabel_inj s s' c c' hxl
  subst s'
  subst c'
  rw [← R_opposite, Equiv.symm_apply_apply] at hc'
  have hq := child_input hc hk hk' hp hd hdp hc'
  exact ⟨k', d.opposite, hk', hq, rfl, (R_opposite s d).symm⟩

set_option linter.constructorNameAsVariable false in
/-- **Whole-U* contact of the FUP family** (conditional on the checker). -/
theorem fup_contact (hc : fupCheck = true) (s : Fin 4) (k : Nat) (hk : k < 7884)
    (tile : PhysicalTile 3 String) (e : Direction 3) (ht : tile ∈ starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (fupTile s k) tile e) :
    ∃ p, predOf k = some p ∧
      ((e = R s p ∧ ∃ label : String, fupTile s k (R s p) = some label ∧
          tile (R s p).opposite = some label) ∨
        (∃ k' q, k' < 7884 ∧ predOf k' = some q ∧ tile = fupTile s k' ∧ e.opposite = R s q) ∨
        (∃ s' label, tile ∈ (r5Inventory.family (Fam.fan s')).stock ∧ fupTile s k e = some label ∧
          tile e.opposite = some label ∧
          (label =
              Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Fup.String.outerFrame
              s) (Tile.Construction.Passes.Fup.String.fanEven s) ∨
            label =
                Tile.Construction.Frames.Frozen.label
                (Tile.Construction.Passes.Fup.String.outerFrame s)
                (Tile.Construction.Passes.Fup.String.fanOdd s)))) := by
  obtain ⟨p, hp, hmask⟩ := out_mask hc k hk
  refine ⟨p, hp, ?_⟩
  obtain ⟨label, hX, hT⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
  obtain ⟨d, rfl⟩ : ∃ d, R s d = e := ⟨(R s).symm e, Equiv.apply_symm_apply _ _⟩
  by_cases hdp : d = p
  · subst hdp
    exact Or.inl ⟨rfl, label, hX, hT⟩
  have hX' := hX
  rw [fupTile_apply, Equiv.symm_apply_apply] at hX'
  obtain ⟨x, hx, hxl⟩ := Option.map_eq_some_iff.mp hX'
  obtain ⟨c, hcd, rfl⟩ := Option.map_eq_some_iff.mp hx
  subst hxl
  by_cases hfan : c.val = 7884 ∨ c.val = 7885
  · rcases Tile.Construction.Family.FNs.fanNs_owner tile ht _ _ hT (labelName_ha s c hfan _) with
      ⟨s', hs'⟩ | ⟨s', hs'⟩
    · exact Or.inr (Or.inl (fup_partner hc s k hk p hp d hdp c hcd s' tile hs' hT))
    · refine Or.inr (Or.inr ⟨s', _, hs', hX, hT, ?_⟩)
      rcases labelName_fan s c hfan with h | h
      · exact Or.inl (by rw [h])
      · exact Or.inr (by rw [h])
  · rcases Tile.Construction.Family.FNs.fupNs_owner tile ht _ _ hT (labelName_hu s c hfan _) with
      ⟨s', hs'⟩ | ⟨s', hs'⟩
    · exact Or.inr (Or.inl (fup_partner hc s k hk p hp d hdp c hcd s' tile hs' hT))
    · exfalso
      obtain ⟨hz, parity, hpar⟩ := Tile.Construction.Passes.Cbp.FupFace.cbp_hu s' tile hs' _ _ hT
        (labelName_hu s c hfan _)
      -- the CBP launch is the FUP label 3 or 434 of the same side
      have hc' : c.val = 3 ∨ c.val = 434 := by
        rw [cbpFrame_eq] at hpar
        cases parity with
        | false =>
          rw [(launch_eq s').1] at hpar
          exact Or.inr (congrArg Fin.val (fupLabel_inj s' s _ _ hpar).2)
        | true =>
          rw [(launch_eq s').2] at hpar
          exact Or.inl (congrArg Fin.val (fupLabel_inj s' s _ _ hpar).2)
      -- the row carries it on `-z`
      have hzm : d = ⟨2, .negative⟩ := by
        have h1 : R s d = ⟨2, .negative⟩ := by
          rw [← Direction.opposite_opposite (R s d), hz]
          rfl
        rw [← R_symm_zm s, ← h1, Equiv.symm_apply_apply]
      have hb := hmask d c (by rw [hcd]) hdp
      rw [hzm, idx_zm] at hb
      have hpf := pair_free hc c.val c.isLt 4 (by decide)
      rw [oppIdx_4] at hpf
      rcases hc' with h | h
      · rw [h] at hb hpf
        exact hpf ⟨hb, mask_4578⟩
      · rw [h] at hb hpf
        exact hpf ⟨hb, mask_4613⟩

/-- **Whole-U* contact of the FUP family.** For every side `s` and row `k < 7884`, a positive
bond of `fupTile s k` with a U* tile is its assigned input face, a FUP row of the same side on
that row's input face, or the FUP → FAN launch into a FAN tile carrying the launch label. -/
theorem fup_positive_contact (s : Fin 4) (k : Nat) (hk : k < 7884)
    (tile : PhysicalTile 3 String) (e : Direction 3) (ht : tile ∈ starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (fupTile s k) tile e) :
    ∃ p, predOf k = some p ∧
      ((e = R s p ∧ ∃ label : String, fupTile s k (R s p) = some label ∧
          tile (R s p).opposite = some label) ∨
        (∃ k' q, k' < 7884 ∧ predOf k' = some q ∧ tile = fupTile s k' ∧ e.opposite = R s q) ∨
        (∃ s' label, tile ∈ (r5Inventory.family (Fam.fan s')).stock ∧ fupTile s k e = some label ∧
          tile e.opposite = some label ∧
          (label =
              Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Fup.String.outerFrame
              s) (Tile.Construction.Passes.Fup.String.fanEven s) ∨
            label =
                Tile.Construction.Frames.Frozen.label
                (Tile.Construction.Passes.Fup.String.outerFrame s)
                (Tile.Construction.Passes.Fup.String.fanOdd s)))) :=
  fup_contact Tile.Construction.Passes.Fup.CheckRun.fupCheck_true s k hk tile e ht hpos

end Tile.Construction.Passes.Fup.Contact



end

-- source: Tile.Construction.Orientation.Fup
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Fup

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Passes.Fup.Contact (fupTile R fupTile_apply)

open Tile.Construction.Passes.Fup.Check (predOf)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock nonblank)

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairStock.E
    Tile.Construction.Passes.Delay.DepositRepairStock.N starInventory

theorem hin : ∀ s : Src, (tileRaw s (input s)).isSome = true
  | .fup _ _ _ _ _ _ h => h

/-- FUP rows: the successors are FUP rows of the same side on their inputs, or FAN. -/
theorem fup_case (s : Fin 4) (k : ℕ) (hk : k < 7884) (p : Direction 3) (hp : predOf k = some p)
    (hmem : fupTile s k ∈ starInventory.stock) (hin : (fupTile s k (R s p)).isSome = true) :
    Case (.fup s k hk p hp hmem hin) := by
  intro u e hu hpos
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw (fupTile s k)
      u e at hpos
  obtain ⟨label, -, hT⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
  obtain ⟨p', hp', h⟩ := Tile.Construction.Passes.Fup.Contact.fup_positive_contact s k hk u e hu
      hpos
  rw [hp] at hp'
  cases hp'
  rcases h with ⟨h, -⟩ | ⟨k', q, hk', hq, hx, hd⟩ | ⟨s', l, hfan, -, hl, hlab⟩
  · exact Or.inl h
  · subst hx
    refine Or.inr (Or.inl ⟨.fup s k' hk' q hq hu ?_, rfl, hd⟩)
    rw [← hd, hT]
    rfl
  · exact Or.inr (Or.inr ⟨s, s', l, hfan, hl, hlab⟩)

/-- **Every source of the block satisfies its case.** -/
theorem case : ∀ s : Src, Case s
  | .fup s k hk p hp hmem hin => fup_case s k hk p hp hmem hin

end Tile.Construction.Orientation.Fup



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

open Tile.Construction.Passes.Fan.SpellInj (Apart apart_ne labelName_injective)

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

/-- **Every tile of the installed FAN family of side `s` is `fanTile s t`, `t` FAN-owned.** -/
theorem mem_fan_stock (s : Fin 4) (u : PhysicalTile 3 String)
    (hu : u ∈ (r5Inventory.family (Fam.fan s)).stock) :
    ∃ t ∈ Tile.Construction.Passes.Fan.String.ownFamily.stock, u = fanTile s t := by
  change u ∈ (Tile.Construction.Passes.Fan.String.family s).stock at hu
  obtain ⟨w, hw, rfl⟩ := (Tile.Construction.Passes.Fan.String.mem_family_iff s u).mp hu
  obtain ⟨t, ht, rfl⟩ := (Tile.Construction.Passes.Fan.String.mem_sourceFamily_iff s w).mp hw
  exact ⟨t, ht, rfl⟩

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

theorem tok_apart : ∀ s s' : Fin 4, s ≠ s' → Apart (fanTok s) (fanTok s') ∧
    Apart (bfTok s) (bfTok s') := by
  decide +kernel

theorem fan_bf_apart : ∀ s s' : Fin 4, Apart (fanTok s) (bfTok s') ∧
    Apart (bfTok s) (fanTok s') := by
  decide +kernel

theorem head_or (s : Fin 4) (g : Label) :
    ∃ T r, Tile.Construction.Passes.Fan.String.labelName s g = "c43-r1-" ++ (T ++ r) ∧
      ((isBF g = false ∧ T = fanTok s) ∨ (isBF g = true ∧ T = bfTok s)) := by
  cases hb : isBF g
  · obtain ⟨r, hr⟩ := labelName_fanHead s g hb
    exact ⟨_, r, hr, Or.inl ⟨rfl, rfl⟩⟩
  · obtain ⟨r, hr⟩ := labelName_bfHead s g hb
    exact ⟨_, r, hr, Or.inr ⟨rfl, rfl⟩⟩

/-- **A framed FAN side spelling determines the side and the typed label.** -/
theorem framed_inj {s s' : Fin 4} {g g' : Label}
    (h : Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Fan.String.outerFrame s)
        (Tile.Construction.Passes.Fan.String.labelName s g) =
      Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Fan.String.outerFrame s')
          (Tile.Construction.Passes.Fan.String.labelName s' g')) :
    s = s' ∧ g = g' := by
  by_cases hs : s = s'
  · subst hs
    exact ⟨rfl, labelName_injective s (Tile.Construction.Frames.Frozen.label_injective _ h)⟩
  · exfalso
    obtain ⟨T, r, hr, hT⟩ := head_or s g
    obtain ⟨T', r', hr', hT'⟩ := head_or s' g'
    rw [hr, hr'] at h
    unfold Tile.Construction.Frames.Frozen.label at h
    simp only [String.append_assoc] at h
    have h2 := (String.append_right_inj _).mp h
    have hA : Apart T T' := by
      rcases hT with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rcases hT' with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact (tok_apart s s' hs).1
      · exact (fan_bf_apart s s').1
      · exact (fan_bf_apart s s').2
      · exact (tok_apart s s' hs).2
    exact apart_ne hA _ _ h2

theorem serial_label {xs : List Tile.Construction.Passes.Fan.StructuralGuide.Pt}
    {producer : Tile.Construction.Passes.Fan.StructuralGuide.Pt}
    {incoming : Label} {edge : Nat → Label} {finalPort : Option (Direction 3 × Label)}
    {i : Fin xs.length} {e : Direction 3} {g : Label}
    (h : Tile.Construction.Passes.Fan.Route.serialTile xs producer incoming edge finalPort i e =
        some g) :
    g = incoming ∨ (∃ k, g = edge k) ∨ ∃ d, finalPort = some (d, g) := by
  simp only [Tile.Construction.Passes.Fan.Route.serialTile] at h
  by_cases h1 : e = Tile.Construction.Passes.Fan.StructuralGuide.toward
      (Tile.Construction.Passes.Fan.Route.point xs i)
      (Tile.Construction.Passes.Fan.Route.prior xs producer i)
  · rw [if_pos h1] at h
    cases h
    split
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨_, rfl⟩)
  · rw [if_neg h1] at h
    split at h
    · rename_i hout
      split at hout
      · cases hout
        split_ifs at h
        cases h
        exact Or.inr (Or.inl ⟨_, rfl⟩)
      · split_ifs at h
        cases h
        exact Or.inr (Or.inr ⟨_, hout⟩)
    · simp at h

theorem role_shared (p : Parity) (r : Tile.Construction.Passes.Fan.StructuralRouteRoles.Role)
    (d : Direction 3) (g : Label)
    (h : Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile p r d = some g)
    (hs : Tile.Construction.Passes.Fan.OpenFaces.SharedStationLabel g) : ∃ q, g = .bfLaunch q := by
  cases r with
  | tail i =>
      dsimp only [Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile] at h
      rcases serial_label h with rfl | ⟨k, rfl⟩ | ⟨d', hd'⟩
      · ((
            first
                | (exfalso; exact hs)
                | exact ⟨_, rfl⟩))
      · ((
            first
                | (exfalso; exact hs)
                | exact ⟨_, rfl⟩))
      · cases hd'; ((
                       first
                           | (exfalso; exact hs)
                           | exact ⟨_, rfl⟩))
  | tailFork =>
      dsimp only [Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile,
          Tile.Construction.Passes.Fan.Route.tailForkTile] at h
      split_ifs at h <;> cases h <;> ((
                                         first
                                             | (exfalso; exact hs)
                                             | exact ⟨_, rfl⟩))
  | lowerFirst i =>
      dsimp only [Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile] at h
      rcases serial_label h with rfl | ⟨k, rfl⟩ | ⟨d', hd'⟩
      · ((
            first
                | (exfalso; exact hs)
                | exact ⟨_, rfl⟩))
      · ((
            first
                | (exfalso; exact hs)
                | exact ⟨_, rfl⟩))
      · cases hd'; ((
                       first
                           | (exfalso; exact hs)
                           | exact ⟨_, rfl⟩))
  | lowerMiddle i =>
      dsimp only [Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile] at h
      rcases serial_label h with rfl | ⟨k, rfl⟩ | ⟨d', hd'⟩
      · ((
            first
                | (exfalso; exact hs)
                | exact ⟨_, rfl⟩))
      · ((
            first
                | (exfalso; exact hs)
                | exact ⟨_, rfl⟩))
      · cases hd'; ((
                       first
                           | (exfalso; exact hs)
                           | exact ⟨_, rfl⟩))
  | west i =>
      dsimp only [Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile, westTile] at h
      split_ifs at h <;> cases h <;> ((
                                         first
                                             | (exfalso; exact hs)
                                             | exact ⟨_, rfl⟩))
  | middleFork =>
      dsimp only [Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile,
          Tile.Construction.Passes.Fan.Route.middleForkTile] at h
      split_ifs at h <;> cases h <;> ((
                                         first
                                             | (exfalso; exact hs)
                                             | exact ⟨_, rfl⟩))
  | head i =>
      dsimp only [Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile,
          Tile.Construction.Passes.Fan.Route.headTile] at h
      split_ifs at h
      · split at h
        · cases h; ((
                       first
                           | (exfalso; exact hs)
                           | exact ⟨_, rfl⟩))
        · rcases serial_label h with rfl | ⟨k, rfl⟩ | ⟨d', hd'⟩
          · ((
                first
                    | (exfalso; exact hs)
                    | exact ⟨_, rfl⟩))
          · ((
                first
                    | (exfalso; exact hs)
                    | exact ⟨_, rfl⟩))
          · cases hd'
      · rcases serial_label h with rfl | ⟨k, rfl⟩ | ⟨d', hd'⟩
        · ((
              first
                  | (exfalso; exact hs)
                  | exact ⟨_, rfl⟩))
        · ((
              first
                  | (exfalso; exact hs)
                  | exact ⟨_, rfl⟩))
        · cases hd'
  | gate k =>
      dsimp only [Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile, gateTile] at h
      split_ifs at h <;> cases h <;> ((
                                         first
                                             | (exfalso; exact hs)
                                             | exact ⟨_, rfl⟩))

/-- **Shared labels in a FAN-owned tile**: the FUP entry header label, only on `zm`, or the gate's
BF launch. -/
theorem own_shared (t : PhysicalTile 3 Label) (ht : t ∈
    Tile.Construction.Passes.Fan.String.ownFamily.stock)
    (d : Direction 3) (g : Label) (hd : t d = some g)
    (hs : Tile.Construction.Passes.Fan.OpenFaces.SharedStationLabel g) :
    (d = zm ∧ ∃ q, g = .north (.lo q .header 3)) ∨ ∃ q, g = .bfLaunch q := by
  rw [Tile.Construction.Passes.Fan.String.ownFamily, Tile.Construction.Family.Family.stock_union,
      Finset.mem_union] at ht
  rcases ht with ht | ht
  · obtain ⟨p, s, b, q, hq⟩ := (Tile.Construction.Passes.Fan.Station.mem_stationFamily_stock_iff
      t).mp ht
    rcases Tile.Construction.Passes.Fan.OpenFaces.station_face_private_or_entry p s b (q, t) hq d g
        hd with
      hp | ⟨-, -, hdz, hg⟩
    · exact absurd hs hp
    · exact Or.inl ⟨hdz, p, hg⟩
  · obtain ⟨⟨p, r⟩, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    exact Or.inr (role_shared p r d g hd hs)

theorem shared_header (q : Parity) :
    Tile.Construction.Passes.Fan.OpenFaces.SharedStationLabel (.north (.lo q .header 3)) := trivial

/-- The header label in a FAN-owned tile is on its input. -/
theorem header_input {t : PhysicalTile 3 Label} (ht : t ∈
    Tile.Construction.Passes.Fan.String.ownFamily.stock)
    {d : Direction 3} {q : Parity} (hd : t d = some (.north (.lo q .header 3))) :
    d = Tile.Construction.Passes.Fan.Orientation.input t := by
  rcases own_shared t ht d _ hd (shared_header q) with ⟨hz, -⟩ | ⟨q', hq'⟩
  · subst hz
    exact Tile.Construction.Passes.Fan.Orientation.input_of_recv ht hd rfl
  · cases hq'

/-- **The FAN child of the FUP block is a source of this block on that face.** -/
theorem fanChild_src (u : PhysicalTile 3 String) (e : Direction 3) (hu : u ∈ starInventory.stock)
    (h : Tile.Construction.Orientation.Fup.FanChild u e) : ∃ s : Src, tileRaw s = u ∧ e.opposite =
        input s := by
  obtain ⟨s, s', label, hfan, hl, hlab⟩ := h
  obtain ⟨t', ht', rfl⟩ := mem_fan_stock s' u hfan
  obtain ⟨d', hd'⟩ : ∃ d', turnJ (Tile.Construction.Passes.Fan.String.outerFrame s') d' =
      e.opposite :=
    ⟨_, Equiv.apply_symm_apply _ _⟩
  rw [← hd', fanTile_face] at hl
  obtain ⟨g', hg', rfl⟩ := Option.map_eq_some_iff.mp hl
  have hq : ∃ q : Parity, Tile.Construction.Frames.Frozen.label
      (Tile.Construction.Passes.Fup.String.outerFrame s)
      (if q then Tile.Construction.Passes.Fup.String.fanOdd s else
                  Tile.Construction.Passes.Fup.String.fanEven s) =
          Tile.Construction.Frames.Frozen.label
        (Tile.Construction.Passes.Fan.String.outerFrame s')
            (Tile.Construction.Passes.Fan.String.labelName s' g') := by
    rcases hlab with h1 | h1
    · exact ⟨false, h1.symm⟩
    · exact ⟨true, h1.symm⟩
  obtain ⟨q, hq⟩ := hq
  rw [← Tile.Construction.Passes.Fan.Links.HeaderLabel.fan_header_label] at hq
  obtain ⟨rfl, rfl⟩ := framed_inj (s := s) (hq.trans rfl)
  refine ⟨.fan s t' ht' hu, rfl, ?_⟩
  change e.opposite = turnJ (Tile.Construction.Passes.Fan.String.outerFrame s)
      (Tile.Construction.Passes.Fan.Orientation.input t')
  rw [← hd', ← header_input ht' hg']

end Tile.Construction.Orientation.Fan



end

-- source: Tile.Construction.Orientation.OrientationCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.OrientationCertificate

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock ordinaryHead)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- Every original FUP source now has its FAN launch child in the sum. -/
theorem fup_case_proof (s : Tile.Construction.Orientation.Fup.Src) : SumCase (.fup s) := by
  intro u e hu hpos
  rcases Tile.Construction.Orientation.Fup.case s u e hu hpos with h | ⟨child,ht,hi⟩ | h
  · exact Or.inl h
  · exact Or.inr ⟨.fup child,ht,hi⟩
  · obtain ⟨child,ht,hi⟩ := Tile.Construction.Orientation.Fan.fanChild_src u e hu h
    exact Or.inr ⟨.fan child,ht,hi⟩

end Tile.Construction.Orientation.OrientationCertificate



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Orientation in
open Tile.Construction.Orientation.OrientationCertificate in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory) in
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock ordinaryHead) in
theorem solution :
    ∀ (s : Tile.Construction.Orientation.Fup.Src),
    SumCase (.fup s) :=
  @Tile.Construction.Orientation.OrientationCertificate.fup_case_proof
end
