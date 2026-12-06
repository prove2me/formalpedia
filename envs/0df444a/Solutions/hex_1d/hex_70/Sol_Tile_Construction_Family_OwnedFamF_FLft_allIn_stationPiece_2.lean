-- Prove2me | solution 2 for Tile.Construction.Family.OwnedFamF.FLft.allIn_stationPiece
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-27T17:44:03.252605+00:00
-- url     : https://prove2.me/submissions/cd7d256a-19ec-465b-ba5b-fa0c4d4eb15b

import Definitions.hex_15.hex_c2.Def_Tile_Construction_Family_FChainLft_grp
import Definitions.hex_1f.hex_48.Def_Tile_Construction_Passes_Delay_StemClash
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
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Delay.StemClash
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StemClash

open Tile.Construction.Family.OwnedCore

/-- A clash survives any extension of both sides. -/
theorem clash_ext :
    ∀ {a b a' b' : List Char}, Clash a b = true → a <+: a' → b <+: b' → ¬ a' <+: b'
  | [], _, _, _, h, _, _ => by simp [Clash] at h
  | _ :: _, [], _, _, h, _, _ => by simp [Clash] at h
  | x :: xs, y :: ys, a', b', h, ⟨ra, ha⟩, ⟨rb, hb⟩ => by
    subst ha; subst hb
    rintro ⟨r, hr⟩
    simp only [List.cons_append, List.append_assoc, List.cons.injEq] at hr
    obtain ⟨hxy, hr⟩ := hr
    simp only [Clash, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    rcases h with h | h
    · exact h hxy
    · exact clash_ext h (List.prefix_append xs ra) (List.prefix_append ys rb)
        ⟨r, by rw [List.append_assoc]; exact hr⟩

theorem clash_comm : ∀ a b : List Char, Clash a b = Clash b a
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [Clash, clash_comm xs ys]
    cases h : (x == y) <;> simp_all [bne, BEq.comm]

/-- A common prefix does not change a clash. -/
theorem clash_append_left : ∀ (x a b : List Char), Clash (x ++ a) (x ++ b) = Clash a b
  | [], _, _ => rfl
  | c :: x, a, b => by
    simp only [List.cons_append, Clash, bne_self_eq_false, Bool.false_or]
    exact clash_append_left x a b

/-- A clash survives extending both sides, as a `Clash` fact. -/
theorem clash_mono : ∀ {a b : List Char} (c d : List Char), Clash a b = true →
    Clash (a ++ c) (b ++ d) = true
  | [], _, _, _, h => by simp [Clash] at h
  | _ :: _, [], _, _, h => by simp [Clash] at h
  | x :: xs, y :: ys, c, d, h => by
    simp only [List.cons_append, Clash, Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (clash_mono c d h)

/-- Separation from a clash with every head. -/
theorem sep_of_clash {p : String} {H : List String}
    (h : ∀ q ∈ H, Clash p.toList q.toList = true) : Sep p H := by
  intro q hq
  have hc := h q hq
  refine ⟨clash_ext hc (List.prefix_refl _) (List.prefix_refl _), ?_⟩
  rw [clash_comm] at hc
  exact clash_ext hc (List.prefix_refl _) (List.prefix_refl _)

/-- The port words are prefix-free once closed by `[` (a fact about 14 short words). -/
theorem northPorts_clash :
    ∀ w ∈ northPorts.map String.toList, ∀ w' ∈ northPorts.map String.toList, w ≠ w' →
    Clash (w ++ ['[']) (w' ++ ['[']) = true := by decide +kernel

/-- Two base continuations: different ports clash in the port word, the same port in what
follows `[`. -/
theorem port_clash {w w' t q : List Char} (u : List Char)
    (hw : w ∈ northPorts.map String.toList) (hw' : w' ∈ northPorts.map String.toList)
    (htq : Clash t q = true) : Clash (w ++ '[' :: t) (w' ++ '[' :: (q ++ u)) = true := by
  by_cases e : w = w'
  · subst e
    rw [clash_append_left]
    simp only [Clash, bne_self_eq_false, Bool.false_or]
    have h := clash_mono [] u htq
    rwa [List.append_nil] at h
  · have h := clash_mono t (q ++ u) (northPorts_clash w hw w' hw' e)
    simpa only [List.append_assoc, List.singleton_append] using h

/-- A base stem `northBase ++ port ++ "[" ++ t` separates from a covered `H` when `t` clashes
with every continuation of `Q`. -/
theorem sep_cover_north {Q : List (List Char)} {HO H : List String} (c : NorthCover Q HO H)
    {w : List Char} (hw : w ∈ northPorts.map String.toList) (p : String) {t : List Char}
    (hp : p.toList = northBase.toList ++ (w ++ '[' :: t)) (hq : ∀ q ∈ Q, Clash t q = true) :
    Sep p H := by
  apply sep_of_clash
  intro h hh
  rw [hp]
  rcases c h hh with ⟨w', hw', q, hq', u, hu⟩ | ⟨_, hc⟩
  · rw [hu, clash_append_left]
    exact port_clash u hw hw' (hq q hq')
  · have h' := clash_mono (w ++ '[' :: t) [] hc
    rwa [List.append_nil] at h'

/-- Any other stem separates from a covered `H` by one clash with `northBase` and its clashes
with the literal heads `HO`. -/
theorem sep_cover_other {Q : List (List Char)} {HO H : List String} (c : NorthCover Q HO H)
    (p : String) (hb : Clash p.toList northBase.toList = true)
    (ho : ∀ h ∈ HO, Clash p.toList h.toList = true) : Sep p H := by
  apply sep_of_clash
  intro h hh
  rcases c h hh with ⟨w', _, q, _, u, hu⟩ | ⟨hmem, _⟩
  · rw [hu]
    have h' := clash_mono [] (w' ++ '[' :: (q ++ u)) hb
    rwa [List.append_nil] at h'
  · exact ho h hmem

/-- **Cover check for a stem list.** The stems `P`, decoded once, are classified by `E`; one
Boolean check over `E` separates every stem from a covered `H`. -/
theorem sep_cover_entries {Q : List (List Char)} {HO H : List String} (c : NorthCover Q HO H)
    {P : List String} {E : List (Option (List Char × List Char) × List Char)}
    {NB : List Char} {PL HOL : List (List Char)}
    (hNB : northBase.toList = NB) (hPL : northPorts.map String.toList = PL)
    (hHO : HO.map String.toList = HOL) (hP : P.map String.toList = E.map Prod.snd)
    (hE : E.all (entryOK Q NB PL HOL) = true) : ∀ p ∈ P, Sep p H := by
  intro p hp
  have hm : p.toList ∈ E.map Prod.snd := hP ▸ List.mem_map_of_mem hp
  obtain ⟨⟨o, s⟩, he, hs⟩ := List.mem_map.mp hm
  have hx : entryOK Q NB PL HOL (o, s) = true := List.all_eq_true.mp hE (o, s) he
  dsimp only at hs
  subst hs
  rcases o with _ | ⟨w, t⟩
  · simp only [entryOK, Bool.and_eq_true, List.all_eq_true] at hx
    obtain ⟨hb, ho⟩ := hx
    exact sep_cover_other c p (by rw [hNB]; exact hb)
      (fun h hh => ho _ (hHO ▸ List.mem_map_of_mem hh))
  · simp only [entryOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hx
    obtain ⟨⟨hst, hw⟩, hq⟩ := hx
    exact sep_cover_north c (hPL ▸ hw) p (by rw [hNB]; exact hst) hq

/-- **Cover check for a head list.** The heads `H`, decoded once, are checked by one Boolean
pass (`headOK`), instead of one certificate per head. -/
theorem cover_of_check {Q : List (List Char)} {HO H : List String} {NB : List Char}
    {PL HOL HL : List (List Char)}
    (hNB : northBase.toList = NB) (hPL : northPorts.map String.toList = PL)
    (hHO : HO.map String.toList = HOL) (hH : H.map String.toList = HL)
    (hc : HL.all (headOK Q NB PL HOL) = true) : NorthCover Q HO H := by
  intro h hh
  have hm : h.toList ∈ HL := hH ▸ List.mem_map_of_mem hh
  have hx := List.all_eq_true.mp hc h.toList hm
  simp only [headOK, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true,
    decide_eq_true_eq] at hx
  rcases hx with ⟨w, hw, q, hq, hpre⟩ | ⟨hmem, hcl⟩
  · obtain ⟨u, hu⟩ := List.isPrefixOf_iff_prefix.mp hpre
    refine Or.inl ⟨w, hPL ▸ hw, q, hq, u, ?_⟩
    rw [hNB, ← hu]
    simp only [List.append_assoc, List.cons_append]
  · refine Or.inr ⟨?_, by rw [hNB]; exact hcl⟩
    rw [← hHO] at hmem
    obtain ⟨h', hh', he⟩ := List.mem_map.mp hmem
    have e : h' = h := by
      calc h' = String.ofList h'.toList := (String.ofList_toList).symm
        _ = String.ofList h.toList := by rw [he]
        _ = h := String.ofList_toList
    exact e ▸ hh'

/-- `sep_cover_entries` with the entries computed by `classify`. -/
theorem sep_cover_auto {Q : List (List Char)} {HO H : List String} (c : NorthCover Q HO H)
    {P : List String}
    (hE : ((P.map String.toList).map (fun pc =>
        (classify northBase.toList (northPorts.map String.toList) pc, pc))).all
        (entryOK Q northBase.toList (northPorts.map String.toList) (HO.map String.toList)) = true) :
    ∀ p ∈ P, Sep p H :=
  sep_cover_entries c rfl rfl rfl (by simp [List.map_map]) hE

/-- Separation of a stem list from a head list, from the clash of their character lists. -/
theorem sep_all_of_lists {P H : List String} {PL HL : List (List Char)}
    (hP : P.map String.toList = PL) (hH : H.map String.toList = HL)
    (h : PL.all (fun a => HL.all (fun b => Clash a b)) = true) : ∀ p ∈ P, Sep p H := by
  intro p hp q hq
  have ha : p.toList ∈ PL := hP ▸ List.mem_map_of_mem hp
  have hb : q.toList ∈ HL := hH ▸ List.mem_map_of_mem hq
  have hc : Clash p.toList q.toList = true :=
    List.all_eq_true.mp (List.all_eq_true.mp h _ ha) _ hb
  refine ⟨clash_ext hc (List.prefix_refl _) (List.prefix_refl _), ?_⟩
  rw [clash_comm] at hc
  exact clash_ext hc (List.prefix_refl _) (List.prefix_refl _)

end Tile.Construction.Passes.Delay.StemClash



end

-- source: Tile.Construction.Family.OwnedFamFStems
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamF

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedSplit

/-- Every head is a base label `northBase ++ port ++ "[o,o:kQ" ++ …` or a head of `hOther`
(which clashes with `northBase`): one Boolean check over the heads
(`Tile.Construction.Passes.Delay.StemClash.cover_of_check`). -/
theorem H_cover : Tile.Construction.Passes.Delay.StemClash.NorthCover [qL] hOther H := by
    (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
        exact Tile.Construction.Passes.Delay.StemClash.cover_of_check rfl rfl rfl rfl
            (by decide +kernel)))

theorem fRest_sep : ∀ p ∈ fRest, Sep p H := by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (exact Tile.Construction.Passes.Delay.StemClash.sep_cover_auto H_cover (by decide +kernel)))

theorem Pre.intro {p ℓ : String} (hs : Sep p H) (hp : p.toList <+: ℓ.toList) : Pre ℓ :=
  ⟨p, hs, hp⟩

theorem Stem.lit {ℓ : String} (h : Pre ℓ) : Stem ℓ := by
  obtain ⟨p, hs, t, ht⟩ := h
  refine ⟨p, String.ofList t, hs, ?_⟩
  calc ℓ = String.ofList ℓ.toList := (String.ofList_toList).symm
    _ = String.ofList (p.toList ++ t) := by rw [ht]
    _ = String.ofList p.toList ++ String.ofList t := String.ofList_append
    _ = p ++ String.ofList t := by rw [String.ofList_toList]

theorem Stem.append {ℓ : String} (h : Stem ℓ) (x : String) : Stem (ℓ ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc ..⟩

theorem Stem.pre {ℓ : String} (h : Stem ℓ) : Pre ℓ := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, hp, by rw [String.toList_append]; exact List.prefix_append _ _⟩

theorem Pre.of_sep {p : String} (hp : Sep p H) : Pre p :=
  Pre.intro hp (List.prefix_refl _)

theorem fHead_sep : ∀ p ∈ fHead, Sep p H :=
  Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl (by decide +kernel)

/-- `northBase`, the port words, the tails and the listed stems as character lists. -/
def northBaseC : List Char := ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e', ',']

def northPortsC : List (List Char) :=
  [['l', 'o'],
   ['l', 'n'],
   ['b', 'i'],
   ['c', 'p'],
   ['b', 'r', 'a', 'n', 'c', 'h'],
   ['q'],
   ['d'],
   ['s', 'a'],
   ['s', 't', 'o', 'r', 'e'],
   ['n', 'p'],
   ['e', 'v', 'e', 'n', '-', 'j', 'o', 'g'],
   ['e', 'v', 'e', 'n', '-', 'd', 'r', 'o', 'p'],
   ['o', 'd', 'd', '-', 'r', 'e', 'p', 'a', 'i', 'r'],
   ['r', 'e', 't', 'u', 'r', 'n']]

def tailsC : List (List Char) :=
  [['e'],
   ['o', ',', 'o', ':', 'k', 'T'],
   ['o', ',', 'o', ':', 'k', 'D'],
   ['o', ',', 'o', ':', 'k', 'L']]

def stemsC : List (List Char) :=
  [['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r', 'i', 'd', 'g', 'e', ',', 'e'],
   ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'i', 'n', '[', 'e'],
   ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e'],
   ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'f', 'o', 'r', 'k', '[', 'e'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'e'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r', 'i', 'd', 'g', 'e', ',', 'o', ',', 'o', ':', 'k', 'T'],
   ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'i', 'n', '[', 'o', ',', 'T'],
   ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'o', ',', 'T'],
   ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'f', 'o', 'r', 'k', '[', 'o', ',', 'T'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r', 'i', 'd', 'g', 'e', ',', 'o', ',', 'o', ':', 'k', 'D'],
   ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'i', 'n', '[', 'o', ',', 'D'],
   ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'o', ',', 'D'],
   ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'f', 'o', 'r', 'k', '[', 'o', ',', 'D'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r', 'i', 'd', 'g', 'e', ',', 'o', ',', 'o', ':', 'k', 'L'],
   ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'i', 'n', '[', 'o', ',', 'L'],
   ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'o', ',', 'L'],
   ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'f', 'o', 'r', 'k', '[', 'o', ',', 'L'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'o', ',', 'T'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'o', ',', 'D'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'o', ',', 'L'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'o', ',', 'I'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'o', ',', 'Q', '6', 'S', 'E', 'R', '-', 'l'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'o', ',', 'd', 'o', 'r', 'm', 'a', 'n', 't', '-', 'b'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'o', ',', 'd', 'o', 'r', 'm', 'a', 'n', 't', '-', 'T'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'o', ',', 'd', 'o', 'r', 'm', 'a', 'n', 't', '-', 'L'],
   ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 't'],
   ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'l'],
   ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'w'],
   ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'h'],
   ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'd'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 't'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 'l'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 'w'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 'a'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 'u'],
   ['c', '4', '3', '-', 'r', '1', '-', 's', 'h', 'e', 'a', 'r', '['],
   ['U', 'N', 'U', 'S', 'E', 'D', '-', 'E', 'X', 'C', 'U', 'R', 'S', 'I', 'O', 'N', '-', 'L', 'A', 'B', 'E', 'L'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e', ',', 'l', 'o', '[', 'o', ',', 'o', ':', 'k', 'Q', '6', 'S', 'E', 'R', '.', 'H', 'E', 'A', 'D', ',']]

theorem northBaseC_eq : Tile.Construction.Passes.Delay.StemClash.northBase.toList = northBaseC := by decide +kernel

theorem northPortsC_eq : Tile.Construction.Passes.Delay.StemClash.northPorts.map String.toList = northPortsC := by decide +kernel

theorem stemsC_eq : (fRest ++ fHead).map String.toList = stemsC := by decide +kernel

/-- The search `stem_lit` ran, on the characters of a label: a base stem `northBase ++ port ++ "[" ++
tail` whose tail clashes with `qL`, or a listed stem of `fRest`/`fHead`, as a prefix. -/
def stemCheck (l : List Char) : Bool :=
  (northBaseC.isPrefixOf l && northPortsC.any fun w => tailsC.any fun t =>
      (w ++ '[' :: t).isPrefixOf (l.drop northBaseC.length) && Tile.Construction.Passes.Delay.StemClash.Clash t qL) ||
    stemsC.any fun p => p.isPrefixOf l

/-- Soundness of `stemCheck`: `sep_cover_north` for a base stem, `fRest_sep`/`fHead_sep` otherwise. -/
theorem Pre.of_check {s : String} (h : stemCheck s.toList = true) : Pre s := by
  simp only [stemCheck, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true,
    List.isPrefixOf_iff_prefix] at h
  rcases h with ⟨hb, w, hw, t, -, hp, hq⟩ | ⟨p, hp, hps⟩
  · rw [← northPortsC_eq] at hw
    refine Pre.intro (p := String.ofList (northBaseC ++ (w ++ '[' :: t)))
      (Tile.Construction.Passes.Delay.StemClash.sep_cover_north H_cover hw _ (t := t)
        (by rw [String.toList_ofList, northBaseC_eq])
        (fun q hq' => by rw [List.mem_singleton.1 hq']; exact hq)) ?_
    rw [String.toList_ofList, ← List.prefix_iff_eq_append.1 hb]
    exact (List.prefix_append_right_inj _).2 hp
  · rw [← stemsC_eq] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    rcases List.mem_append.1 hq with hq | hq
    · exact Pre.intro (fRest_sep q hq) hps
    · exact Pre.intro (fHead_sep q hq) hps

end Tile.Construction.Family.OwnedFamF



end

-- source: Tile.Construction.Family.OwnedFamFLft
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Family.OwnedFamF

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Seed.RootedNative (NoStartIn)

namespace FLft

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Reader

open Tile.Construction.Passes.Lift.Lft1Store

open Tile.Construction.Passes.Lift.Lft1Return

open Tile.Construction.Passes.Lift.Lft1Guide

open Tile.Construction.Passes.Lift.Lft1Station

open Tile.Construction.Passes.Lift.Lft1Route

open Tile.Construction.Passes.Lift.Lft1Shear

theorem ba_left (a b : ByteArray) (i : Nat) (h : i < a.size) : (a ++ b)[i]? = a[i]? := by
  have h' : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
  rw [getElem?_pos (a ++ b) i h', getElem?_pos a i h, ByteArray.getElem_append_left h]

theorem ba_right (a b : ByteArray) (i : Nat) (h : a.size ≤ i) (h2 : i < a.size + b.size) :
    (a ++ b)[i]? = b[i - a.size]? := by
  have h' : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
  have h'' : i - a.size < b.size := by omega
  rw [getElem?_pos (a ++ b) i h', getElem?_pos b (i - a.size) h'',
    ByteArray.getElem_append_right h]

/-- A pattern that can start neither inside `h` nor inside `x` cannot start inside `h ++ x`
(each start position already disagrees inside its own piece). -/
theorem noStartIn_append {h x pat : String} (hh : NoStartIn h pat) (hx : NoStartIn x pat) :
    NoStartIn (h ++ x) pat := by
  intro q hq
  rw [String.toByteArray_append, ByteArray.size_append] at hq
  rw [String.toByteArray_append, ByteArray.size_append]
  by_cases hlt : q < h.toByteArray.size
  · obtain ⟨k, hk, hqk, hne⟩ := hh q hlt
    refine ⟨k, hk, by omega, ?_⟩
    rw [ba_left _ _ _ hqk]
    exact hne
  · obtain ⟨k, hk, hqk, hne⟩ := hx (q - h.toByteArray.size) (by omega)
    refine ⟨k, hk, by omega, ?_⟩
    rw [ba_right _ _ _ (by omega) (by omega)]
    have e : q + k - h.toByteArray.size = q - h.toByteArray.size + k := by omega
    rw [e]
    exact hne

theorem Pre.append {ℓ : String} (h : Pre ℓ) (x : String) : Pre (ℓ ++ x) :=
  ((Stem.lit h).append x).pre

theorem LStem.lit {ℓ : String} (h : LftGood ℓ) : LStem ℓ := Or.inl ⟨ℓ, "", h, by simp⟩

theorem LStem.append {ℓ : String} (h : LStem ℓ) (x : String) : LStem (ℓ ++ x) := by
  rcases h with ⟨p, rest, hp, rfl⟩ | ⟨h, rest, hh, rfl⟩ | ⟨h, rest, hh, rfl⟩
  · exact Or.inl ⟨p, rest ++ x, hp, String.append_assoc ..⟩
  · exact Or.inr (Or.inl ⟨h, rest ++ x, hh, by simp only [String.append_assoc]⟩)
  · exact Or.inr (Or.inr ⟨h, rest ++ x, hh, by simp only [String.append_assoc]⟩)

/-- The state name after an odd head: one of the three alternatives of `LStem`. -/
theorem lft_state_lstem (h : String) (hh : LHead h) (s : State) :
    LStem (h ++ Tile.Construction.Passes.Lift.Lft1Control.sourceStateName s) := by
  obtain ⟨hp, h1, h2⟩ := hh
  have good : ∀ x y : String, NoStartIn ("L" ++ x) "LFT1.END.LFT1D" →
      NoStartIn ("L" ++ x) "LFT1D" → LStem (h ++ ("L" ++ x ++ y)) := by
    intro x y hx1 hx2
    refine Or.inl ⟨h ++ ("L" ++ x), y, ⟨?_, noStartIn_append h1 hx1, noStartIn_append h2 hx2⟩,
      by simp only [String.append_assoc]⟩
    rw [← String.append_assoc]
    exact Pre.append hp x
  unfold Tile.Construction.Passes.Lift.Lft1Control.sourceStateName
  generalize Tile.Construction.Passes.Lift.Lft1Control.stateName s = m
  cases m with
  | q c =>
    have e : ("LFT1.q" : String) = "L" ++ "FT1.q" := by decide
    dsimp only [Tile.Construction.Passes.Lift.Lft1Control.renderStateName]
    rw [e]
    exact good _ _ (by decide) (by decide)
  | header =>
    have e : ("LFT1.H" : String) = "L" ++ "FT1.H" ++ "" := by decide
    dsimp only [Tile.Construction.Passes.Lift.Lft1Control.renderStateName]
    rw [e]
    exact good _ _ (by decide) (by decide)
  | final key =>
    cases key with
    | D =>
      dsimp only [Tile.Construction.Passes.Lift.Lft1Control.renderStateName,
          Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey]
      exact Or.inr (Or.inl ⟨h, "", ⟨hp, h1, h2⟩, by
        rw [show ("LFT1.END." ++ "LFT1D" : String) = "LFT1.END.LFT1D" ++ "" by decide]⟩)
    | T =>
      have e : ("LFT1.END." ++ "LFT1T" : String) = "L" ++ "FT1.END.LFT1T" ++ "" := by decide
      dsimp only [Tile.Construction.Passes.Lift.Lft1Control.renderStateName,
          Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey]
      rw [e]
      exact good _ _ (by decide) (by decide)
    | dormantBad =>
      have e : ("LFT1.END." ++ "dormant-bad" : String) =
          "L" ++ "FT1.END.dormant-bad" ++ "" := by decide
      dsimp only [Tile.Construction.Passes.Lift.Lft1Control.renderStateName,
          Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey]
      rw [e]
      exact good _ _ (by decide) (by decide)

/-- An odd head followed by the key `LFT1D`. -/
theorem lft_keyD_lstem (h : String) (hh : LHead h) : LStem (h ++ "LFT1D") :=
  Or.inr (Or.inr ⟨h, "", hh, by simp⟩)

/-- An odd head followed by the key `LFT1T`. -/
theorem lft_keyT_lstem (h : String) (hh : LHead h) : LStem (h ++ "LFT1T") := by
  obtain ⟨hp, h1, h2⟩ := hh
  have e : ("LFT1T" : String) = "L" ++ "FT1T" := by decide
  refine Or.inl ⟨h ++ "LFT1T", "", ⟨?_, noStartIn_append h1 (by decide),
    noStartIn_append h2 (by decide)⟩, by simp⟩
  rw [e, ← String.append_assoc]
  exact Pre.append hp _

/-- The odd reset head: `c43-r1-reset-start[o,L` is a stem of `fRest`, and neither renaming
pattern starts inside the head. -/
theorem resetHead_odd : LHead "c43-r1-reset-start[o," := by
  have h1 : NoStartIn "c43-r1-reset-start[o," "LFT1.END.LFT1D" := by decide
  have h2 : NoStartIn "c43-r1-reset-start[o," "LFT1D" := by decide
  refine ⟨?_, h1, h2⟩
  simp only [String.reduceAppend]
  exact Pre.of_sep (fRest_sep _ (by unfold fRest; ((repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))

/-- Every LIFT_1 north17 station port: parity, then (at parity `o`) the state name. -/
theorem northPort_lstem (g : NorthPort) : LStem (northPortSpell g) := by
  cases g with
  | lo p s n | ln p s n | bi p s | cp p s | branch p s b | q p s b | d p s b | sa p s b =>
    cases p <;>
      (dsimp only
          [northPortSpell, northBase, Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName,
          paritySpell]
       ((
           ((try simp only [↓reduceIte, ← String.append_assoc,
               String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                repeat (first
                                    | (exact LStem.lit ⟨by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel))), by decide +kernel, by decide +kernel⟩)
                                    | (with_reducible refine lft_state_lstem _ ?_ _; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in ((exact ⟨by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel)))))), by decide +kernel, by decide +kernel⟩))))
                                    | apply LStem.append)))))))
  | store tr e | northPath tr e | evenJog tr e | evenDrop tr e | oddRepair tr e
    | returnPath tr e | bridge tr e o =>
    obtain ⟨p, c, rb, wb, nx⟩ := tr
    cases p <;>
      (dsimp only [northPortSpell, northBase, transitionTuple,
        Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName, paritySpell]
       ((
           ((try simp only [↓reduceIte, ← String.append_assoc,
               String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                repeat (first
                                    | (exact LStem.lit ⟨by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel))), by decide +kernel, by decide +kernel⟩)
                                    | (with_reducible refine lft_state_lstem _ ?_ _; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in ((exact ⟨by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel)))))), by decide +kernel, by decide +kernel⟩))))
                                    | apply LStem.append)))))))

theorem guidePort_lstem (p : Parity) (q : State) (g : GuidePort) :
    LStem (guidePortSpell p q g) := by
  cases g <;> cases p <;> (dsimp only [guidePortSpell, paritySpell]; ((
                                                                         ((try simp only [↓reduceIte, ← String.append_assoc,
                                                                             String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                              repeat (first
                                                                                                  | (exact LStem.lit ⟨by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel))), by decide +kernel, by decide +kernel⟩)
                                                                                                  | (with_reducible refine lft_state_lstem _ ?_ _; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in ((exact ⟨by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel)))))), by decide +kernel, by decide +kernel⟩))))
                                                                                                  | apply LStem.append)))))))

/-- The station reset start: the token is `LFT1D`, `LFT1T`, `dormant-bad` or
`dormant-<state name>`. -/
theorem resetStartSpell_lstem (p : Parity) (q : State) :
    LStem (resetStartSpell p q) := by
  cases p
  · dsimp only [resetStartSpell, paritySpell]
    ((
        ((try simp only [↓reduceIte, ← String.append_assoc,
            String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                             repeat (first
                                 | (exact LStem.lit ⟨by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel))), by decide +kernel, by decide +kernel⟩)
                                 | (with_reducible refine lft_state_lstem _ ?_ _; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in ((exact ⟨by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel)))))), by decide +kernel, by decide +kernel⟩))))
                                 | apply LStem.append))))))
  · dsimp only [resetStartSpell, paritySpell]
    simp only [← String.append_assoc, String.reduceAppend]
    apply LStem.append
    dsimp only [resetTokenSpell]
    split
    · exact lft_keyD_lstem _ resetHead_odd
    · exact lft_keyT_lstem _ resetHead_odd
    · ((
          ((try simp only [↓reduceIte, ← String.append_assoc,
              String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                               repeat (first
                                   | (exact LStem.lit ⟨by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel))), by decide +kernel, by decide +kernel⟩)
                                   | (with_reducible refine lft_state_lstem _ ?_ _; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in ((exact ⟨by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel)))))), by decide +kernel, by decide +kernel⟩))))
                                   | apply LStem.append))))))
    · ((
          ((try simp only [↓reduceIte, ← String.append_assoc,
              String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                               repeat (first
                                   | (exact LStem.lit ⟨by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel))), by decide +kernel, by decide +kernel⟩)
                                   | (with_reducible refine lft_state_lstem _ ?_ _; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in ((exact ⟨by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel)))))), by decide +kernel, by decide +kernel⟩))))
                                   | apply LStem.append))))))

section Generic

variable {P : String → Prop}

theorem allIn_nil : AllIn P [] := by simp [AllIn]

theorem allIn_cons {x : Move} {xs : List Move} :
    AllIn P (x :: xs) ↔ TileIn P x.2 ∧ AllIn P xs := by simp [AllIn]

theorem allIn_append {xs ys : List Move} :
    AllIn P (xs ++ ys) ↔ AllIn P xs ∧ AllIn P ys := by
  simp only [AllIn, List.mem_append]
  exact ⟨fun h => ⟨fun x hx => h x (.inl hx), fun x hx => h x (.inr hx)⟩,
    fun h x hx => hx.elim (h.1 x) (h.2 x)⟩

theorem allIn_map {α : Type} (f : α → Move) (xs : List α) :
    AllIn P (xs.map f) ↔ ∀ a ∈ xs, TileIn P (f a).2 := by simp [AllIn]

theorem allIn_flatMap {α : Type} (f : α → List Move) (xs : List α) :
    AllIn P (xs.flatMap f) ↔ ∀ a ∈ xs, AllIn P (f a) := by
  simp only [AllIn, List.mem_flatMap]
  exact ⟨fun h a ha x hx => h x ⟨a, ha, hx⟩, fun h x ⟨a, ha, hx⟩ => h a ha x hx⟩

theorem tileIn_tile2 (d₁ : Direction 3) (g₁ : String) (d₂ : Direction 3) (g₂ : String)
    (h₁ : P g₁) (h₂ : P g₂) : TileIn P (tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [tile2] at h
  split_ifs at h <;> cases h <;> assumption

variable (hsh : ∀ g k, P (shearLabel g k))

include hsh

end Generic

theorem tileIn_readerTile (p : Parity) (s : State) (b : Bool) (role : Role) :
    TileIn LStem (readerTile p s b role) := by
  intro e l h
  cases role <;> simp only [readerTile] at h <;> split_ifs at h <;> cases h <;>
    exact northPort_lstem _

theorem allIn_readerPiece (p : Parity) (s : State) (b : Bool) :
    AllIn LStem (readerPiece p s b) := by
  simp only [readerPiece, allIn_map]
  intro role _
  exact tileIn_readerTile p s b role

theorem allIn_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    AllIn LStem (rawStorePiece p s b) := by
  cases p <;>
    simp only [rawStorePiece, oddTerminal, evenTerminal, startTile, startSecondTile,
      bridgeStartTile, northCornerTile, northRunTile, reduceCtorEq, ↓reduceIte,
      allIn_append, allIn_cons, allIn_nil, allIn_map, and_true] <;>
    and_intros <;>
    first
      | ((exact tileIn_tile2 _ _ _ _ (northPort_lstem _) (northPort_lstem _)))
      | (intro i _; ((exact tileIn_tile2 _ _ _ _ (northPort_lstem _) (northPort_lstem _))))

theorem tileIn_changedStoreTile (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 String) (ht : TileIn LStem t) :
    TileIn LStem (changedStoreTile p s b q t) := by
  intro e l h
  simp only [changedStoreTile] at h
  split_ifs at h
  · cases h; exact northPort_lstem _
  · cases h; exact northPort_lstem _
  · exact ht e l h

theorem allIn_nativeStorePiece (p : Parity) (s : State) (b : Bool) :
    AllIn LStem (nativeStorePiece p s b) := by
  simp only [nativeStorePiece, allIn_flatMap]
  rintro ⟨q, t⟩ hmem
  have ht : TileIn LStem t := allIn_rawStorePiece p s b _ hmem
  have htr := tileIn_changedStoreTile p s b q t ht
  dsimp only
  split
  · exact allIn_cons.mpr ⟨by simp only [storeBridge]; ((exact tileIn_tile2 _ _ _ _ (northPort_lstem _) (northPort_lstem _))),
      allIn_cons.mpr ⟨htr, allIn_nil⟩⟩
  · exact allIn_cons.mpr ⟨htr, allIn_nil⟩

theorem tileIn_returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    TileIn LStem (returnTile p s b i) := by
  intro e l h
  simp only [returnTile] at h
  split_ifs at h <;> cases h <;> exact northPort_lstem _

theorem tileIn_changedReturnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    TileIn LStem (changedReturnTile p s b i) := by
  intro e l h
  simp only [changedReturnTile] at h
  split_ifs at h
  · cases h; exact northPort_lstem _
  · cases h; exact northPort_lstem _
  · exact tileIn_returnTile p s b i e l h

theorem tileIn_changedLoTile (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 String) (ht : TileIn LStem t) :
    TileIn LStem (changedLoTile p s b q t) := by
  intro e l h
  simp only [changedLoTile] at h
  split_ifs at h <;>
    first | (cases h; exact guidePort_lstem _ _ _) | exact ht e l h

theorem allIn_nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    AllIn LStem (nativeReturnPiece p s b) := by
  simp only [nativeReturnPiece, allIn_append]
  constructor
  · simp only [nativeReturnPath, allIn_flatMap]
    intro i _
    try dsimp only
    split
    · exact allIn_cons.mpr ⟨tileIn_changedReturnTile p s b i,
        allIn_cons.mpr ⟨by simp only [returnBridge]; ((exact tileIn_tile2 _ _ _ _ (northPort_lstem _) (northPort_lstem _))), allIn_nil⟩⟩
    · exact allIn_cons.mpr ⟨tileIn_changedReturnTile p s b i, allIn_nil⟩
  · cases p <;>
      simp only [oddLoTail, evenLoTail, reduceCtorEq, ↓reduceIte, allIn_map,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] <;>
      and_intros <;>
      exact tileIn_changedLoTile _ _ _ _ _ (by ((exact tileIn_tile2 _ _ _ _ (northPort_lstem _) (northPort_lstem _))))

theorem tileIn_guideTile (p : Parity) (q : State) (i : Fin 63) :
    TileIn LStem (guideTile p q i) := by
  intro e l h
  simp only [guideTile] at h
  split_ifs at h <;> cases h <;> exact guidePort_lstem _ _ _

theorem tileIn_forkTile (p : Parity) (s : State) (b : Bool) :
    TileIn LStem (forkTile p s b) := by
  intro e l h
  simp only [forkTile] at h
  split_ifs at h
  · cases h; exact guidePort_lstem _ _ _
  · cases h; exact northPort_lstem _
  · cases h; exact resetStartSpell_lstem _ _

/-- Every face of a LIFT_1 source station carries a rename-stable stem. -/
theorem allIn_stationPiece_proof (p : Parity) (s : State) (b : Bool) :
    AllIn LStem (stationPiece p s b) := by
  simp only [stationPiece, nativeStationPiece, allIn_append, allIn_cons, allIn_nil,
    and_true]
  refine ⟨⟨⟨⟨allIn_readerPiece p s b, allIn_nativeStorePiece p s b⟩,
    allIn_nativeReturnPiece p s b⟩, ?_⟩, tileIn_forkTile p s b⟩
  simp only [guidePiece, allIn_map]
  intro i _
  exact tileIn_guideTile p _ i

end FLft

end Tile.Construction.Family.OwnedFamF



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Family in
open Tile.Construction.Family.OwnedFamF in
open Tile.Construction.Family.OwnedFamF.FLft in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Seed.RootedNative (NoStartIn) in
open Tile.Construction.Passes.Lift.Lft1Control in
open Tile.Construction.Passes.Lift.Lft1Spelling in
open Tile.Construction.Passes.Lift.Lft1Reader in
open Tile.Construction.Passes.Lift.Lft1Store in
open Tile.Construction.Passes.Lift.Lft1Return in
open Tile.Construction.Passes.Lift.Lft1Guide in
open Tile.Construction.Passes.Lift.Lft1Station in
open Tile.Construction.Passes.Lift.Lft1Route in
open Tile.Construction.Passes.Lift.Lft1Shear in
theorem solution :
    ∀ (p : Parity) (s : State) (b : Bool),
    AllIn LStem (stationPiece p s b) :=
  @Tile.Construction.Family.OwnedFamF.FLft.allIn_stationPiece_proof
end
