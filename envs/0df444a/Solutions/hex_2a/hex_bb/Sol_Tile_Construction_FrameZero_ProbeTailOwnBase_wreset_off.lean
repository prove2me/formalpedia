-- Prove2me | solution 1 for Tile.Construction.FrameZero.ProbeTailOwnBase.wreset_off
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-27T19:06:43.487889+00:00
-- url     : https://prove2.me/submissions/1c730b52-4435-467b-b181-c62d1ee1efc8

import Definitions.hex_47.hex_f7.Def_Tile_Construction_FrameZero_ProbeTailOwnBase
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
import Init.Core
import Init.Data.Char.Basic
import Init.Data.Option.Basic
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
import Lean
import Lean.Elab.Tactic
import Mathlib.Computability.Primrec.List
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Infix
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Init.Control.Id
import Init.Data.Array.Basic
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
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.BasicAux
import Init.Data.List.FinRange
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.List.Sublist
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Lemmas
import Init.Data.Ord.Basic
import Init.Data.Sum.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Zero
import Init.GetElem
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.PropLemmas
import Init.SizeOf
import Init.Util
import Init.WF
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.List.Defs
import Mathlib.Data.List.Monad
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.SProd
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Defs
import Mathlib.Order.Defs.LinearOrder
import Std.Data.String.ToNat
import Definitions.hex_52.hex_2a.Def_Tile_Construction_FrameZero_DropSourceInvariants_grp

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Prefix.Index
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Index

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {Label : Type} [DecidableEq Label]

attribute [instance] Recipe.finite

namespace Recipe

variable (R : Recipe Label)

theorem mem_stock_iff {t : PhysicalTile 3 Label} :
    t ∈ R.stock ↔ ∃ r : R.RawIndex, R.faces r = t := by
  simp [stock]

theorem gen_surjective (i : R.Index) : ∃ r : R.RawIndex, R.faces r = R.gen i :=
  R.mem_stock_iff.mp i.2

end Recipe

end Tile.Construction.Prefix.Index



end

-- source: Tile.Construction.Family.ProbeTailOwnStrings
section

set_option autoImplicit false

namespace Tile.Construction.Family.ProbeTailOwnStrings

open Tile.Construction.Frames.Frozen (label suffix)

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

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

/-- A separating literal is itself outside the namespace. -/
theorem not_headIn_lit {H : List String} {ℓ : String} (h : Sep ℓ H) : ¬ HeadIn H ℓ := by
  have := not_headIn_of_sep (rest := "") h
  rwa [String.append_empty] at this

end Tile.Construction.Family.ProbeTailOwnStrings



end

-- source: Tile.Construction.FrameZero.ProbeTailOwnBase
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ProbeTailOwnBase

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Construction.Family.ProbeTailOwnStrings

open Tile.Construction.FrameZero.ProbeTailOwnClass

open Tile.Construction.FrameZero.ProbeTailOwnFibre (ClassShaped)

section Q6SER

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

end Q6SER

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

section WorkingReset

open Tile.Construction.Prefix.WorkingReset

/-- A stem that is a prefix of the label separates it from the heads: both are prefixes of the label, hence comparable. -/
theorem p5_not_headIn_of_prefix {H : List String} {p ℓ : String} (hp : Tile.Construction.Family.ProbeTailOwnStrings.Sep p H)
    (hpre : p.toList <+: ℓ.toList) : ¬ HeadIn H ℓ := by
  rintro ⟨h, hh, hpre'⟩
  obtain ⟨hD1, hD2⟩ := hp h hh
  rcases List.prefix_or_prefix_of_prefix hpre' hpre with h' | h'
  · exact hD2 h'
  · exact hD1 h'

theorem p5_prefix_append_left {p a : String} (b : String) (h : p.toList <+: a.toList) :
    p.toList <+: (a ++ b).toList := by
  rw [String.toList_append]
  exact h.trans (List.prefix_append _ _)

/-- No PROBE or reset head is comparable with `c43-r1-Q`. -/
theorem p5_sep_stemQ : Tile.Construction.Family.ProbeTailOwnStrings.Sep "c43-r1-Q" HP5 := by decide +kernel

/-- No PROBE or reset head is comparable with `c43-r1-reset-start[o,Q`. -/
theorem p5_sep_stemR : Tile.Construction.Family.ProbeTailOwnStrings.Sep "c43-r1-reset-start[o,Q" HP5 := by decide +kernel

theorem p5_not_cls_stemQ {ℓ : String} (h : "c43-r1-Q".toList <+: ℓ.toList) : ¬ P5Cls ℓ :=
  p5_not_headIn_of_prefix p5_sep_stemQ h

theorem p5_not_cls_stemR {ℓ : String} (h : "c43-r1-reset-start[o,Q".toList <+: ℓ.toList) :
    ¬ P5Cls ℓ :=
  p5_not_headIn_of_prefix p5_sep_stemR h

theorem namespace_off (l : String) : ¬ P5Cls (namespaceReset l) := by
  dsimp only [namespaceReset]
  (apply p5_not_cls_stemQ; (repeat (with_reducible apply p5_prefix_append_left)); decide +kernel)

theorem first_off (a : Tile.Construction.Prefix.Stitch.ResetPhase) : ¬ P5Cls (firstLabel a) := by
  cases a <;> dsimp only [firstLabel, namespaceReset, resetEntry] <;> (first | (apply p5_not_cls_stemQ; (repeat (with_reducible apply p5_prefix_append_left)); decide +kernel) | (apply p5_not_cls_stemR; (repeat (with_reducible apply p5_prefix_append_left)); decide +kernel))

theorem final_off (a : Tile.Construction.Prefix.Stitch.ResetPhase) : ¬ P5Cls (finalLabel a) := by
  cases a <;> dsimp only [finalLabel, namespaceReset, returnEntry] <;> (apply p5_not_cls_stemQ; (repeat (with_reducible apply p5_prefix_append_left)); decide +kernel)

theorem edge_off (a : Tile.Construction.Prefix.Stitch.ResetPhase) (k : Nat) : ¬ P5Cls
    (edge a k) := by
  dsimp only [edge, namespaceReset]
  (apply p5_not_cls_stemQ; (repeat (with_reducible apply p5_prefix_append_left)); decide +kernel)

theorem reset_role_off (r : ResetRole) (e : Direction 3) (l : String)
    (h : faces r e = some l) : ¬ P5Cls l := by
  cases r with
  | inl pi =>
    obtain ⟨a, i⟩ := pi
    simp only [faces, resetTile] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact first_off _
      | with_reducible exact final_off _
      | with_reducible exact edge_off _ _
  | inr b =>
    cases b <;>
      simp only [faces, resetFork, Bool.false_eq_true, ↓reduceIte] at h <;>
      split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact first_off _
      | with_reducible exact namespace_off _

theorem wreset_off_proof : Off Tile.Construction.Prefix.WorkingReset.family := by
  intro τ hτ e l h
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hτ
  obtain ⟨r, hr⟩ := recipe.gen_surjective i
  change recipe.gen i e = some l at h
  rw [← hr] at h
  exact reset_role_off r e l h

end WorkingReset

section Even

open Tile.Construction.Prefix.EvenStation

end Even

end Tile.Construction.FrameZero.ProbeTailOwnBase



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.FrameZero in
open Tile.Construction.FrameZero.ProbeTailOwnBase in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock (pos xm xp ym yp zm zp) in
open Tile.Construction.Family.ProbeTailOwnStrings in
open Tile.Construction.FrameZero.ProbeTailOwnClass in
open Tile.Construction.FrameZero.ProbeTailOwnFibre (ClassShaped) in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.Spelling in
open Tile.Construction.Prefix.DropSource in
open Tile.Construction.Prefix.WorkingReset in
theorem solution :
    Off Tile.Construction.Prefix.WorkingReset.family :=
  @Tile.Construction.FrameZero.ProbeTailOwnBase.wreset_off_proof
end
