-- Prove2me | solution 1 for Tile.Construction.Seed.CodeBuilderSeed.codeSeedProgram_valid
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T02:47:14.348875+00:00
-- url     : https://prove2.me/submissions/09745551-ad5a-4c44-8f1c-e0466da1cd7a

import Definitions.hex_e7.hex_8f.Def_Tile_Construction_Seed_Seed_grp
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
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
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.DeriveFintype
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Computability.Primrec.List
import Aesop.Search.Queue
import Batteries.Data.Fin.Lemmas
import Init.Core
import Init.Prelude
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Size
import Mathlib.Data.PNat.Xgcd
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Topology.MetricSpace.Antilipschitz
import Init.Classical
import Init.Control.Id
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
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
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.BasicAux
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.List.Perm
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
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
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
import Init.Data.Zero
import Init.Ext
import Init.GetElem
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.PropLemmas
import Init.SizeOf
import Init.Util
import Init.WF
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
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Int
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.SDiff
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
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.PNat.Notation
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
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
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
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.Notation
import Mathlib.Order.OrderDual
import Mathlib.Order.PropInstances
import Mathlib.Order.RelIso.Basic
import Mathlib.Order.SetNotation
import Mathlib.Order.SuccPred.Basic
import Mathlib.Order.TypeTags
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum.Result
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
import Mathlib.Data.Multiset.Basic
import Mathlib.Logic.ExistsUnique

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Checker.FiniteSeedCertificate
section

namespace Tile

namespace Checker

namespace FiniteSeed

open Tile.ATAM

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace Manifest

omit [DecidableEq Label] in
/-- A member of a coordinate-injective manifest is materialized at its named
position with its exact tile value. -/
theorem raw_apply_of_mem_of_position_nodup
    {manifest : Manifest d Label} {cell : SeedCell d Label}
    (hcell : cell ∈ manifest)
    (hnodup : (manifest.map SeedCell.position).Nodup) :
    manifest.raw cell.position = some cell.tile := by
  induction manifest with
  | nil => simp at hcell
  | cons head tail ih =>
      simp only [List.mem_cons] at hcell
      simp only [List.map_cons, List.nodup_cons] at hnodup
      rw [raw]
      rcases hcell with rfl | htail
      · exact Configuration.place_same _ _ _
      · have hne : cell.position ≠ head.position := by
          intro equality
          apply hnodup.1
          rw [← equality]
          exact List.mem_map_of_mem htail
        rw [Configuration.place_of_ne _ _ hne]
        exact ih htail hnodup.2

omit [DecidableEq Label] in
/-- A coordinate absent from a manifest's position list remains vacant in its
materialized raw assembly. -/
theorem raw_apply_none_of_not_mem_position
    (manifest : Manifest d Label) (position : Geometry.Position d)
    (hposition : position ∉ manifest.map SeedCell.position) :
    manifest.raw position = none := by
  induction manifest with
  | nil => simp [raw, Configuration.empty]
  | cons head tail ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at hposition
      rw [raw, Configuration.place_of_ne _ _ hposition.1]
      exact ih hposition.2

end Manifest

end FiniteSeed

end Checker

end Tile



end

-- source: Tile.Construction.Seed.Columns
section

set_option autoImplicit false

namespace Tile.Construction.Seed.Columns

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSeed

theorem dirIndex_dirOf {k : ℕ} (hk : k < 6) : dirIndex (dirOf k) = k := by
  interval_cases k <;> rfl

theorem opposite_dirOf {k : ℕ} (hk : k < 6) : (dirOf k).opposite = dirOf (opp k) := by
  interval_cases k <;> rfl

theorem opp_lt {k : ℕ} (hk : k < 6) : opp k < 6 := by
  interval_cases k <;> decide

theorem step_dirOf {k : ℕ} (hk : k < 6) : (dirOf k).step = pos (dx k) (dy k) (dz k) := by
  interval_cases k <;> funext a <;> fin_cases a <;> rfl

/-- Equal nonblank face codes across direction `k` give a positive bond. -/
theorem bond_pos {e e' : Entry} {k : ℕ} (hk : k < 6) (hne : e.code k ≠ 0)
    (heq : e.code k = e'.code (opp k)) :
    0 < bondStrength physics.interactionLaw e.tile e'.tile (dirOf k) := by
  obtain ⟨n, hn⟩ : ∃ n, e.code k = n + 1 := ⟨e.code k - 1, by omega⟩
  have h1 : e.tile (dirOf k) = some n := by
    simp only [Entry.tile, dirIndex_dirOf hk, hn, decodePort]
  have h2 : e'.tile (dirOf k).opposite = some n := by
    simp only [Entry.tile, opposite_dirOf hk, dirIndex_dirOf (opp_lt hk), ← heq, hn,
      decodePort]
  unfold bondStrength
  rw [h1, h2]
  simp [GluePhysics.interactionLaw, GluePhysics.bond, physics]

theorem pos_eq_iff {a b c a' b' c' : ℤ} :
    pos a b c = pos a' b' c' ↔ a = a' ∧ b = b' ∧ c = c' := by
  constructor
  · intro h
    exact ⟨by simpa [pos] using congrFun h 0, by simpa [pos] using congrFun h 1,
      by simpa [pos] using congrFun h 2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

theorem cellPos_eq_iff {o : Position 3} {i j : ℕ} {e e' : Entry} :
    cellPos o i e = cellPos o j e' ↔
      32 * (i : ℤ) + e.x = 32 * (j : ℤ) + e'.x ∧ e.y = e'.y ∧ e.z = e'.z := by
  unfold cellPos
  rw [add_right_inj, pos_eq_iff]

/-- Moving from a cell across direction `k` lands on the cell whose column
coordinates differ by the unit displacement. -/
theorem translate_step_cellPos {o : Position 3} {i j : ℕ} {e e' : Entry} {k : ℕ}
    (hk : k < 6)
    (hx : 32 * (j : ℤ) + e'.x = 32 * (i : ℤ) + e.x + dx k)
    (hy : e'.y = e.y + dy k) (hz : e'.z = e.z + dz k) :
    Position.translate (dirOf k).step (cellPos o i e) = cellPos o j e' := by
  rw [step_dirOf hk]
  funext a
  fin_cases a <;> simp only [Position.translate, pos, cellPos, Fin.zero_eta, Fin.isValue, Pi.add_apply,
    Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val] <;> linarith

theorem mem_seedManifest {T : Templates} {o : Position 3} {w : List Bool}
    {c : SeedCell 3 Label} :
    c ∈ seedManifest T o w ↔ ∃ i < w.length, ∃ e ∈ colTemplate T w i, c = colCell o i e := by
  simp only [seedManifest, column, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨i, hi, e, he, rfl⟩
    exact ⟨i, hi, e, he, rfl⟩
  · rintro ⟨i, hi, e, he, rfl⟩
    exact ⟨i, hi, e, he, rfl⟩

theorem allBool_iff (p : Bool → Bool) : allBool p = true ↔ ∀ b, p b = true := by
  constructor
  · intro h b
    simp only [allBool, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
    cases b
    · exact h.1
    · exact h.2
  · intro h
    simp [allBool, h]

section Checks

variable {T : Templates} (hT : checksB T = true)

include hT

theorem checks_template (b f l : Bool) : templateB T b f l = true := by
  have h := (Bool.and_eq_true_iff.mp hT).1
  exact (allBool_iff _).mp ((allBool_iff _).mp ((allBool_iff _).mp h b) f) l

theorem checks_adj (b f b' l' : Bool) : adjB (T b f false) (T b' false l') = true := by
  have h := (Bool.and_eq_true_iff.mp hT).2
  exact (allBool_iff _).mp ((allBool_iff _).mp ((allBool_iff _).mp
    ((allBool_iff _).mp h b) f) b') l'

theorem checks_nodup (b f l : Bool) : nodupB (T b f l) = true := by
  have h := checks_template hT b f l
  simp only [templateB, Bool.and_eq_true] at h
  exact h.1.1.1.1.1

theorem checks_walk (b f l : Bool) : walkB T f [] (T b f l) = true := by
  have h := checks_template hT b f l
  simp only [templateB, Bool.and_eq_true] at h
  exact h.1.1.1.1.2

theorem checks_hi (b f l : Bool) : ∀ e ∈ T b f l, e.x ≤ 32 := by
  have h := checks_template hT b f l
  simp only [templateB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.2

theorem checks_lo (b l : Bool) : ∀ e ∈ T b false l, -1 ≤ e.x := by
  have h := checks_template hT b false l
  simp only [templateB, Bool.and_eq_true, Bool.false_or, List.all_eq_true,
    decide_eq_true_eq] at h
  exact h.1.1.2

theorem checks_bridge (b f : Bool) : bridgeB (T b f true) = true := by
  have h := checks_template hT b f true
  simp only [templateB, Bool.and_eq_true, Bool.not_true, Bool.false_or] at h
  exact h.1.2

end Checks

theorem linkB_iff {e e' : Entry} {k : ℕ} {s : ℤ} :
    linkB e e' k s = true ↔
      k < 6 ∧ e'.x = e.x + dx k + s ∧ e'.y = e.y + dy k ∧ e'.z = e.z + dz k ∧
        e.code k ≠ 0 ∧ e.code k = e'.code (opp k) := by
  simp only [linkB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq]
  tauto

theorem sameCoord_false {e e' : Entry} (h : (!sameCoord e e') = true) :
    ¬(e.x = e'.x ∧ e.y = e'.y ∧ e.z = e'.z) := by
  rintro ⟨hx, hy, hz⟩
  simp [sameCoord, hx, hy, hz] at h

theorem nodupB_map (o : Position 3) (i : ℕ) :
    ∀ l : List Entry, nodupB l = true → (l.map (cellPos o i)).Nodup
  | [], _ => List.nodup_nil
  | e :: rest, h => by
      simp only [nodupB, Bool.and_eq_true, List.all_eq_true] at h
      refine List.nodup_cons.mpr ⟨?_, nodupB_map o i rest h.2⟩
      intro hmem
      obtain ⟨e', he', heq⟩ := List.mem_map.mp hmem
      obtain ⟨hx, hy, hz⟩ := cellPos_eq_iff.mp heq
      exact sameCoord_false (h.1 e' he') ⟨by omega, hy.symm, hz.symm⟩

section Separation

variable {T : Templates} (hT : checksB T = true) (o : Position 3)

include hT

theorem colTemplate_hi (w : List Bool) (i : ℕ) : ∀ e ∈ colTemplate T w i, e.x ≤ 32 :=
  checks_hi hT _ _ _

theorem colTemplate_lo (w : List Bool) {i : ℕ} (hi : i ≠ 0) :
    ∀ e ∈ colTemplate T w i, -1 ≤ e.x := by
  have h0 : (i == 0) = false := by simpa using hi
  unfold colTemplate
  rw [h0]
  exact checks_lo hT _ _

/-- Columns `i < j` share no cell. -/
theorem columns_disjoint (w : List Bool) {i j : ℕ} (hij : i < j) (hj : j < w.length)
    {e e' : Entry} (he : e ∈ colTemplate T w i) (he' : e' ∈ colTemplate T w j) :
    cellPos o i e ≠ cellPos o j e' := by
  intro heq
  obtain ⟨hx, hy, hz⟩ := cellPos_eq_iff.mp heq
  have hhi := colTemplate_hi hT w i e he
  have hlo := colTemplate_lo hT w (by omega : j ≠ 0) e' he'
  have hj1 : j = i + 1 := by omega
  subst hj1
  have hlast : (i + 1 == w.length) = false := by simpa using (by omega : i + 1 ≠ w.length)
  have hfirst : (i + 1 == 0) = false := by simp
  unfold colTemplate at he he'
  rw [hlast] at he
  rw [hfirst] at he'
  have hadj := checks_adj hT (w.getD i false) (i == 0) (w.getD (i + 1) false)
    (i + 1 + 1 == w.length)
  simp only [adjB, List.all_eq_true, List.mem_filter, decide_eq_true_eq] at hadj
  have hx' : e.x = e'.x + 32 := by push_cast at hx; omega
  have := hadj e ⟨he, by omega⟩ e' ⟨he', by omega⟩
  simp [hx', hy, hz] at this

/-- **Distinct positions.** For every word the manifest names every position
at most once. -/
theorem seedManifest_position_nodup (w : List Bool) :
    ((seedManifest T o w).map SeedCell.position).Nodup := by
  have hmap : (seedManifest T o w).map SeedCell.position =
      (List.range w.length).flatMap fun i => (colTemplate T w i).map (cellPos o i) := by
    simp only [seedManifest, column, List.map_flatMap, List.map_map]
    rfl
  rw [hmap, List.nodup_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · unfold colTemplate
    exact nodupB_map o i _ (checks_nodup hT _ _ _)
  · refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range (n := w.length))
    intro i j hi hj hij
    simp only [Function.onFun]
    intro p hp hp'
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    obtain ⟨e', he', heq⟩ := List.mem_map.mp hp'
    exact columns_disjoint hT o w hij (List.mem_range.mp hj) he he' heq.symm

theorem raw_cellPos (w : List Bool) {i : ℕ} (hi : i < w.length) {e : Entry}
    (he : e ∈ colTemplate T w i) :
    (seedManifest T o w).raw (cellPos o i e) = some e.tile :=
  Manifest.raw_apply_of_mem_of_position_nodup (cell := colCell o i e)
    (mem_seedManifest.mpr ⟨i, hi, e, he, rfl⟩) (seedManifest_position_nodup hT o w)

end Separation

section Reach

variable {T : Templates} (hT : checksB T = true) (o : Position 3) (w : List Bool)

theorem edge_symm {T : Templates} {o : Position 3} {w : List Bool} {p q : Position 3}
    (h : edge T o w p q) : edge T o w q p :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

include hT

/-- A checked link between two placed template entries is an edge of the
positive-bond graph (from the parent to the child). -/
theorem edge_of_link {i j : ℕ} (hi : i < w.length) (hj : j < w.length)
    {e e' : Entry} (he : e ∈ colTemplate T w i) (he' : e' ∈ colTemplate T w j)
    {k : ℕ} {s : ℤ} (hlink : linkB e e' k s = true) (hs : 32 * (j : ℤ) + s = 32 * i) :
    edge T o w (cellPos o j e') (cellPos o i e) := by
  obtain ⟨hk, hx, hy, hz, hne, hcode⟩ := linkB_iff.mp hlink
  have hraw := raw_cellPos hT o w hi he
  have hraw' := raw_cellPos hT o w hj he'
  have hstep : Position.translate (dirOf k).step (cellPos o i e) = cellPos o j e' :=
    translate_step_cellPos hk (by rw [hx]; linarith) hy hz
  have hbond : Bonded physics.interactionLaw (seedManifest T o w).raw
      (cellPos o i e) (cellPos o j e') := by
    refine ⟨Face.based (cellPos o i e) (dirOf k), rfl, hstep, ?_⟩
    unfold PositiveBond faceStrength
    simp only [Face.based_cell, Face.based_neighbor, Face.based_direction, hstep, hraw,
      hraw']
    exact bond_pos hk hne hcode
  refine ⟨?_, ?_, hbond.symm⟩
  · simp [Configuration.support, hraw']
  · simp [Configuration.support, hraw]

/-- The certificate walk of column `i`, given that every cell of the previous
column reaches its class anchor. -/
theorem walk_reach {i : ℕ} (hi : i < w.length)
    (hprev : 0 < i → ∀ e' ∈ colTemplate T w (i - 1),
      Relation.ReflTransGen (edge T o w) (anchor T o e'.route) (cellPos o (i - 1) e')) :
    ∀ (pre rest : List Entry), walkB T (i == 0) pre rest = true →
      (∀ e ∈ pre, e ∈ colTemplate T w i ∧
        Relation.ReflTransGen (edge T o w) (anchor T o e.route) (cellPos o i e)) →
      (∀ e ∈ rest, e ∈ colTemplate T w i) →
      ∀ e ∈ rest, Relation.ReflTransGen (edge T o w) (anchor T o e.route) (cellPos o i e) := by
  intro pre rest
  induction rest generalizing pre with
  | nil => intro _ _ _ e he; simp at he
  | cons e rest ih =>
      intro hwalk hpre hmem
      simp only [walkB, Bool.and_eq_true] at hwalk
      have he : e ∈ colTemplate T w i := hmem e List.mem_cons_self
      have hreach : Relation.ReflTransGen (edge T o w) (anchor T o e.route) (cellPos o i e) := by
        have hpar := hwalk.1
        unfold parentB at hpar
        split_ifs at hpar with hpd hprevFlag
        · -- parent in the previous column
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at hpar
          have hi0 : 0 < i := Nat.pos_of_ne_zero hpar.1
          have hok := hpar.2
          simp only [prevOK, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
            List.any_eq_true, beq_iff_eq] at hok
          have hsel : ∃ e' ∈ colTemplate T w (i - 1), e'.route = e.route ∧
              linkB e e' e.pd 32 = true := by
            have hlast : (i - 1 + 1 == w.length) = false := by
              simpa using (by omega : i - 1 + 1 ≠ w.length)
            unfold colTemplate
            rw [hlast]
            rcases hok with ⟨⟨h00, h01⟩, h10, h11⟩
            cases w.getD (i - 1) false <;> cases (i - 1 == 0) <;> assumption
          obtain ⟨e', he', hroute, hlink⟩ := hsel
          have hedge := edge_of_link hT o w hi (by omega) he he' hlink
            (by omega)
          rw [← hroute]
          exact (hprev hi0 e' he').tail hedge
        · -- parent earlier in the same column
          simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hpar
          obtain ⟨e', he'pre, hroute, hlink⟩ := hpar
          obtain ⟨he', hreach'⟩ := hpre e' he'pre
          have hedge := edge_of_link hT o w hi hi he he' hlink (by ring)
          rw [← hroute]
          exact hreach'.tail hedge
        · -- the class anchor itself
          simp only [Bool.and_eq_true, beq_iff_eq] at hpar
          obtain ⟨hi0, hanc⟩ := hpar
          subst hi0
          have hpos : cellPos o 0 e = anchor T o e.route := by
            unfold anchorB at hanc
            unfold anchor
            cases hr : e.route
            · simp only [hr, Bool.false_eq_true, ↓reduceIte, Int.reduceNeg, Bool.and_eq_true,
                beq_iff_eq] at hanc ⊢
              rw [cellPos_eq_iff]; dsimp only; omega
            · simp only [hr, ↓reduceIte, Int.reduceNeg, Bool.and_eq_true, beq_iff_eq] at hanc ⊢
              rw [cellPos_eq_iff]; dsimp only; omega
          rw [hpos]
      refine List.forall_mem_cons.mpr ⟨hreach, ?_⟩
      exact ih (e :: pre) hwalk.2
        (List.forall_mem_cons.mpr ⟨⟨he, hreach⟩, hpre⟩)
        (fun x hx => hmem x (List.mem_cons_of_mem _ hx))

/-- Every cell of every column reaches its class anchor. -/
theorem column_reach : ∀ i, i < w.length → ∀ e ∈ colTemplate T w i,
    Relation.ReflTransGen (edge T o w) (anchor T o e.route) (cellPos o i e) := by
  intro i
  induction i with
  | zero =>
      intro hi
      apply walk_reach hT o w hi (fun h => absurd h (lt_irrefl 0)) [] _ _ (by simp)
        (fun _ h => h)
      exact checks_walk hT _ _ _
  | succ i ih =>
      intro hi
      apply walk_reach hT o w hi (fun _ => by simpa using ih (by omega)) [] _ _ (by simp)
        (fun _ h => h)
      exact checks_walk hT _ _ _

/-- The two class anchors are joined through the bridge of the last column. -/
theorem anchors_joined (hw : w ≠ []) :
    Relation.ReflTransGen (edge T o w) (anchor T o false) (anchor T o true) := by
  have hL : 0 < w.length := List.length_pos_iff.mpr hw
  set i := w.length - 1 with hi_def
  have hi : i < w.length := by omega
  have hlast : (i + 1 == w.length) = true := by simp; omega
  have hbr := checks_bridge hT (w.getD i false) (i == 0)
  simp only [bridgeB, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hbr
  obtain ⟨eB, heB, hB, eA, heA, hA, k, _, hlink⟩ := hbr
  have heB' : eB ∈ colTemplate T w i := by unfold colTemplate; rw [hlast]; exact heB
  have heA' : eA ∈ colTemplate T w i := by unfold colTemplate; rw [hlast]; exact heA
  have hedge := edge_of_link hT o w hi hi heB' heA' hlink (by ring)
  have hA' := column_reach hT o w i hi eA heA'
  have hB' := column_reach hT o w i hi eB heB'
  rw [hA] at hA'
  rw [hB] at hB'
  have hback := Geometry.reflTransGen_symm_of_symm (fun _ _ h => edge_symm h) hB'
  exact (hA'.tail hedge).trans hback

theorem reach_root (hw : w ≠ []) {i : ℕ} (hi : i < w.length) {e : Entry}
    (he : e ∈ colTemplate T w i) :
    Relation.ReflTransGen (edge T o w) (anchor T o false) (cellPos o i e) := by
  have h := column_reach hT o w i hi e he
  cases hr : e.route
  · rw [hr] at h; exact h
  · rw [hr] at h; exact (anchors_joined hT o w hw).trans h

end Reach

theorem dirOf_dirIndex (q : Direction 3) : dirOf (dirIndex q) = q := by
  obtain ⟨a, s⟩ := q
  fin_cases a <;> cases s <;> rfl

theorem dirIndex_lt (q : Direction 3) : dirIndex q < 6 := by
  obtain ⟨a, s⟩ := q
  fin_cases a <;> cases s <;> decide

section Exposed

variable {T : Templates} (hT : checksB T = true) (o : Position 3) (w : List Bool)

include hT

variable {code : ℕ} (hE : exposedB T code = true)

include hE

end Exposed

theorem tile_mem_tileSet {T : Templates} {b f l : Bool} {e : Entry} (he : e ∈ T b f l) :
    e.tile ∈ tileSet T := by
  unfold tileSet
  rw [List.mem_toFinset]
  refine List.mem_map.mpr ⟨e, List.mem_flatMap.mpr ⟨(b, f, l), ?_, he⟩, rfl⟩
  cases b <;> cases f <;> cases l <;> simp [allVars]

end Tile.Construction.Seed.Columns



end

-- source: Tile.Construction.Seed.MacroSeedGlue
section

set_option autoImplicit false

namespace Tile.Construction.Seed.MacroSeedGlue

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSeed

section Sub

variable {α : Type} [DecidableEq α]

/-- Every occupied cell of a manifest's raw assembly comes from a listed cell. -/
theorem raw_eq_some_mem {M : Manifest 3 α} {p : Position 3} {t : PhysicalTile 3 α}
    (h : M.raw p = some t) : ∃ c ∈ M, c.position = p ∧ c.tile = t := by
  induction M with
  | nil => simp [Manifest.raw, Configuration.empty] at h
  | cons c rest ih =>
      rw [Manifest.raw] at h
      by_cases hp : p = c.position
      · subst hp
        rw [Configuration.place_same] at h
        exact ⟨c, List.mem_cons_self .., rfl, Option.some.inj h⟩
      · rw [Configuration.place_of_ne _ _ hp] at h
        obtain ⟨c', hc', h1, h2⟩ := ih h
        exact ⟨c', List.mem_cons_of_mem _ hc', h1, h2⟩

/-- A piece listed inside a position-injective manifest is a subconfiguration of it. -/
theorem raw_isSub_of_subset {P M : Manifest 3 α} (hsub : ∀ c ∈ P, c ∈ M)
    (hM : (M.map SeedCell.position).Nodup) :
    Configuration.IsSubconfiguration P.raw M.raw := by
  intro p t h
  obtain ⟨c, hc, rfl, rfl⟩ := raw_eq_some_mem h
  exact Manifest.raw_apply_of_mem_of_position_nodup (hsub c hc) hM

omit [DecidableEq α] in
/-- Positive bonds survive extension. -/
theorem bonded_mono {β : Type} {law : Model.InteractionLaw β} {A B : RawAssembly 3 β}
    (hAB : Configuration.IsSubconfiguration A B) {p q : Position 3}
    (h : Bonded law A p q) : Bonded law B p q := by
  obtain ⟨f, rfl, rfl, hf⟩ := h
  refine ⟨f, rfl, rfl, ?_⟩
  unfold PositiveBond faceStrength at hf ⊢
  cases hc : A f.cell with
  | none => rw [hc] at hf; simp at hf
  | some t =>
      cases hn : A f.neighbor with
      | none => rw [hc, hn] at hf; simp at hf
      | some u =>
          rw [hc, hn] at hf
          rw [hAB _ _ hc, hAB _ _ hn]
          exact hf

omit [DecidableEq α] in
/-- Positive-bond paths survive extension. -/
theorem reach_mono {β : Type} {law : Model.InteractionLaw β} {A B : RawAssembly 3 β}
    (hAB : Configuration.IsSubconfiguration A B) {p q : Position 3}
    (h : Reach law A p q) : Reach law B p q := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
      obtain ⟨h1, h2, hb⟩ := hstep
      refine ih.tail ⟨?_, ?_, bonded_mono hAB hb⟩
      · intro hnone
        apply h1
        cases hx : A _ with
        | none => rfl
        | some t => rw [hAB _ _ hx] at hnone; exact absurd hnone (by simp)
      · intro hnone
        apply h2
        cases hx : A _ with
        | none => rfl
        | some t => rw [hAB _ _ hx] at hnone; exact absurd hnone (by simp)

omit [DecidableEq α] in
/-- An assembly in which every occupied cell reaches one root is binding-connected. -/
theorem bindingConnected_of_reach_root {β : Type} {law : Model.InteractionLaw β}
    {A : RawAssembly 3 β} (r : Position 3) (hr : ∀ p ∈ A.support, Reach law A p r) :
    BindingConnected law A := by
  intro p hp q hq
  have hsymm : ∀ ⦃x y⦄, RestrictedEdge (Bonded law A) A.support x y →
      RestrictedEdge (Bonded law A) A.support y x :=
    fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩
  exact (hr p hp).trans (reflTransGen_symm_of_symm hsymm (hr q hq))

end Sub

section Move

variable {α β : Type} [DecidableEq α] [DecidableEq β]

theorem move_injective (k : QuarterTurn) (v : Position 3) : Function.Injective (move k v) := by
  intro p q h
  unfold move Position.translate at h
  exact k.rotatePosition_injective (add_left_cancel h)

/-- The moved manifest at a moved cell holds the moved tile. -/
theorem raw_move (k : QuarterTurn) (v : Position 3) (f : α → β) (M : Manifest 3 α)
    (p : Position 3) :
    (movedM k v f M).raw (move k v p) = (M.raw p).map (mapTile f ∘ rotateTile k) := by
  induction M with
  | nil => simp [movedM, Manifest.raw, Configuration.empty]
  | cons c rest ih =>
      simp only [movedM, List.map_cons, Manifest.raw] at ih ⊢
      by_cases hp : p = c.position
      · subst hp
        simp [Configuration.place_same, moveCell]
      · have hne : move k v p ≠ move k v c.position := fun h => hp (move_injective k v h)
        rw [Configuration.place_of_ne _ _ (show move k v p ≠ (moveCell k v f c).position from hne),
          Configuration.place_of_ne _ _ hp]
        exact ih

/-- A positive bond moves to a positive bond, when every relabelled glue is strong. -/
theorem bonded_move (G : GluePhysics α) (H : GluePhysics β) {f : α → β}
    (hf : ∀ a, 0 < H.strength (f a)) (k : QuarterTurn) (v : Position 3) (M : Manifest 3 α)
    {p q : Position 3} (h : Bonded G.interactionLaw M.raw p q) :
    Bonded H.interactionLaw (movedM k v f M).raw (move k v p) (move k v q) := by
  obtain ⟨face, rfl, rfl, hface⟩ := h
  refine ⟨⟨move k v face.cell, k.rotateDirection face.direction⟩, rfl, ?_, ?_⟩
  · simp only [Face.neighbor, move]
    rw [QuarterTurn.rotate_step]
    simp only [Position.translate]
    exact add_left_comm _ _ _
  · have hnb : Face.neighbor ⟨move k v face.cell, k.rotateDirection face.direction⟩ =
        move k v face.neighbor := by
      simp only [Face.neighbor, move]
      rw [QuarterTurn.rotate_step]
      simp only [Position.translate]
      exact add_left_comm _ _ _
    unfold PositiveBond faceStrength at hface ⊢
    rw [hnb]
    simp only
    rw [raw_move, raw_move]
    cases hc : M.raw face.cell with
    | none => rw [hc] at hface; simp at hface
    | some t =>
        cases hn : M.raw face.neighbor with
        | none => rw [hc, hn] at hface; simp at hface
        | some u =>
            rw [hc, hn] at hface
            simp only [Option.map_some, Function.comp]
            unfold bondStrength at hface ⊢
            simp only [GluePhysics.interactionLaw] at hface ⊢
            rw [← QuarterTurn.rotateDirection_opposite]
            simp only [mapTile, rotateTile_apply_rotate]
            cases ht : t face.direction with
            | none => rw [ht] at hface; simp [GluePhysics.bond] at hface
            | some a =>
                cases hu : u face.direction.opposite with
                | none => rw [ht, hu] at hface; simp [GluePhysics.bond] at hface
                | some b =>
                    rw [ht, hu] at hface
                    simp only [GluePhysics.bond] at hface
                    split_ifs at hface with hab
                    · subst hab
                      simp [GluePhysics.bond, hf a]
                    · simp at hface

/-- Positive-bond paths move to positive-bond paths. -/
theorem reach_move (G : GluePhysics α) (H : GluePhysics β) {f : α → β}
    (hf : ∀ a, 0 < H.strength (f a)) (k : QuarterTurn) (v : Position 3) (M : Manifest 3 α)
    {p q : Position 3} (h : Reach G.interactionLaw M.raw p q) :
    Reach H.interactionLaw (movedM k v f M).raw (move k v p) (move k v q) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
      obtain ⟨h1, h2, hb⟩ := hstep
      refine ih.tail ⟨?_, ?_, bonded_move G H hf k v M hb⟩
      · change (movedM k v f M).raw _ ≠ none
        rw [raw_move]; simpa using h1
      · change (movedM k v f M).raw _ ≠ none
        rw [raw_move]; simpa using h2

end Move

end Tile.Construction.Seed.MacroSeedGlue



end

-- source: Tile.Construction.Seed.ColumnsFast
section

set_option autoImplicit false

namespace Tile.Construction.Seed.Columns

theorem distinctBits_sound : ∀ (ks : List ℕ) (m : ℕ), distinctBits ks m = true →
    (∀ x ∈ ks, m.testBit x = false) ∧ ks.Nodup := by
  intro ks
  induction ks with
  | nil => intro m _; simp
  | cons k ks ih =>
      intro m h
      simp only [distinctBits, Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨hk, hrest⟩ := h
      obtain ⟨h1, h2⟩ := ih _ hrest
      have hx : ∀ x ∈ ks, m.testBit x = false ∧ x ≠ k := by
        intro x hx
        have := h1 x hx
        rw [Nat.testBit_or, Bool.or_eq_false_iff, Nat.testBit_two_pow] at this
        exact ⟨this.1, fun hxk => by simp [hxk] at this⟩
      refine ⟨?_, ?_⟩
      · intro x hx'
        rcases List.mem_cons.mp hx' with rfl | hx'
        · exact hk
        · exact (hx x hx').1
      · exact List.nodup_cons.mpr ⟨fun hmem => (hx k hmem).2 rfl, h2⟩

/-- Two entries with the same coordinates have the same key. -/
theorem entryKey_eq_of_sameCoord {e e' : Entry} (h : sameCoord e e' = true) :
    entryKey e = entryKey e' := by
  simp only [sameCoord, Bool.and_eq_true, beq_iff_eq] at h
  simp only [entryKey, wKey, h.1.1, h.1.2, h.2]

/-- Distinct keys give distinct coordinates. -/
theorem nodupB_of_keys : ∀ (l : List Entry), (l.map entryKey).Nodup → nodupB l = true := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons e l ih =>
      intro h
      obtain ⟨hk, hl⟩ := List.nodup_cons.mp h
      simp only [nodupB, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
      refine ⟨fun e' he' => ?_, ih hl⟩
      by_contra hc
      rw [Bool.not_eq_false] at hc
      exact hk (List.mem_map.mpr ⟨e', he', (entryKey_eq_of_sameCoord hc).symm⟩)

theorem nodupB_of_fast {l : List Entry} (h : nodupFast l = true) : nodupB l = true :=
  nodupB_of_keys l (distinctBits_sound _ _ h).2

theorem bridgeB_of_at {tm : List Entry} {w : ℕ × ℕ × ℕ} (h : bridgeAt tm w = true) :
    bridgeB tm = true := by
  unfold bridgeAt at h
  split at h
  · rename_i eB eA hB hA
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have hmB := List.mem_of_getElem? hB
    have hmA := List.mem_of_getElem? hA
    simp only [bridgeB, List.any_eq_true, Bool.and_eq_true]
    refine ⟨eB, hmB, h1, eA, hmA, by simp [h2], ?_⟩
    exact ⟨w.2.2, List.mem_range.mpr h3, h4⟩
  · exact absurd h (by simp)

theorem templateB_of_fast {T : Templates} {W : BridgeWit} {b f l : Bool}
    (h : templateFast T W b f l = true) : templateB T b f l = true := by
  simp only [templateFast, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hn, hw⟩, hx⟩, hf⟩, hb⟩, he⟩ := h
  simp only [templateB, Bool.and_eq_true, Bool.or_eq_true]
  refine ⟨⟨⟨⟨⟨nodupB_of_fast hn, hw⟩, hx⟩, hf⟩, ?_⟩, he⟩
  rcases hb with hb | hb
  · exact Or.inl hb
  · exact Or.inr (bridgeB_of_at hb)

theorem checksB_of_fast {T : Templates} {W : BridgeWit} (h : checksFast T W = true) :
    checksB T = true := by
  simp only [checksFast, Bool.and_eq_true] at h
  unfold checksB
  rw [Bool.and_eq_true]
  refine ⟨(allBool_iff _).mpr fun b => (allBool_iff _).mpr fun f => (allBool_iff _).mpr fun l =>
    templateB_of_fast ((allBool_iff _).mp ((allBool_iff _).mp ((allBool_iff _).mp h.1 b) f) l), h.2⟩

end Tile.Construction.Seed.Columns



end

-- source: Tile.Construction.Seed.ColumnsTdnGenerated
section

set_option autoImplicit false

namespace Tile.Construction.Seed.ColumnsTdn

open Tile.Construction.Seed.Columns

/-- All finite obligations of the eight templates, decided by the kernel (linear-pass form, `Tile.Construction.Seed.ColumnsFast`). -/
theorem templates_checks : checksB templates = true :=
  checksB_of_fast (W := bridgeWit) (by decide +kernel)

end Tile.Construction.Seed.ColumnsTdn



end

-- source: Tile.Construction.Seed.MacroSeedBranch
section

set_option autoImplicit false

namespace Tile.Construction.Seed.MacroSeedBranch

open Tile.Construction.Seed.Columns

section MapChecks

variable (F : Entry → Entry)

variable {F}

theorem nodupB_map (hK : KeepsShape F) : ∀ l : List Entry, nodupB (l.map F) = nodupB l
  | [] => rfl
  | e :: rest => by
    simp only [List.map_cons, nodupB, List.all_map, Function.comp_def, sameCoord, hK.x, hK.y,
      hK.z, nodupB_map hK rest]

theorem adjB_map (hK : KeepsShape F) (l l' : List Entry) :
    adjB (l.map F) (l'.map F) = adjB l l' := by
  simp only [adjB, List.filter_map, List.all_map, Function.comp_def, hK.x, hK.y, hK.z]

theorem rootZ_map (hK : KeepsShape F) (T : Templates) :
    rootZ (fun b f l => (T b f l).map F) = rootZ T := by
  unfold rootZ
  dsimp only
  rw [List.find?_map]
  have hp : ((fun e : Entry => !e.route && e.pd == 6) ∘ F) = fun e => !e.route && e.pd == 6 := by
    funext e
    simp only [Function.comp_apply, hK.route, hK.pd]
  rw [hp]
  cases List.find? (fun e : Entry => !e.route && e.pd == 6) (T false true false) with
  | none => rfl
  | some e => exact hK.z e

theorem anchorB_map (hK : KeepsShape F) (T : Templates) (e : Entry) :
    anchorB (fun b f l => (T b f l).map F) (F e) = anchorB T e := by
  unfold anchorB
  rw [rootZ_map hK T, hK.route, hK.x, hK.y, hK.z]

variable {T : Templates} {P : Entry → Prop}
  (hP : ∀ b f l, ∀ e ∈ T b f l, P e)
  (hL : ∀ e e', P e → P e' → ∀ (k : ℕ) (s : ℤ), (s = 0 ∨ s = 32) → (e.route = true ∨ k = e.pd) →
    linkB e e' k s = true → linkB (F e) (F e') k s = true)

include hP hL

theorem parentB_map (hK : KeepsShape F) (first : Bool) (pre : List Entry) (e : Entry)
    (hpre : ∀ e' ∈ pre, P e') (he : P e) (h : parentB T first pre e = true) :
    parentB (fun b f l => (T b f l).map F) first (pre.map F) (F e) = true := by
  unfold parentB at h ⊢
  rw [hK.pd, hK.prev]
  split_ifs at h ⊢
  · simp only [Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ?_⟩
    have h2 := h.2
    simp only [prevOK, allBool, List.all_eq_true, List.any_eq_true, Bool.and_eq_true,
      beq_iff_eq] at h2 ⊢
    intro b hb f hf
    obtain ⟨e', he', hr, hl⟩ := h2 b hb f hf
    refine ⟨F e', List.mem_map_of_mem he', ?_, ?_⟩
    · rw [hK.route, hK.route]
      exact hr
    · rw [hK.pd]
      exact hL e e' he (hP b f false e' he') _ _ (Or.inr rfl) (Or.inr rfl) hl
  · simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h ⊢
    obtain ⟨e', he', hr, hl⟩ := h
    refine ⟨F e', List.mem_map_of_mem he', ?_, ?_⟩
    · rw [hK.route, hK.route]
      exact hr
    · exact hL e e' he (hpre e' he') _ _ (Or.inl rfl) (Or.inr rfl) hl
  · rw [anchorB_map hK T e]
    exact h

theorem walkB_map (hK : KeepsShape F) (first : Bool) :
    ∀ pre l : List Entry, (∀ e ∈ pre, P e) → (∀ e ∈ l, P e) → walkB T first pre l = true →
      walkB (fun b f l => (T b f l).map F) first (pre.map F) (l.map F) = true
  | _, [], _, _, _ => rfl
  | pre, e :: rest, hpre, hl, h => by
    simp only [walkB, Bool.and_eq_true] at h
    simp only [List.map_cons, walkB, Bool.and_eq_true]
    refine ⟨parentB_map hP hL hK first pre e hpre (hl e List.mem_cons_self) h.1, ?_⟩
    have ih := walkB_map hK first (e :: pre) rest
      (fun e' he' => by
        rcases List.mem_cons.mp he' with rfl | he'
        · exact hl _ List.mem_cons_self
        · exact hpre e' he')
      (fun e' he' => hl e' (List.mem_cons_of_mem _ he')) h.2
    simpa only [List.map_cons] using ih

theorem bridgeB_map (hK : KeepsShape F) (l : List Entry) (hl : ∀ e ∈ l, P e)
    (h : bridgeB l = true) : bridgeB (l.map F) = true := by
  simp only [bridgeB, List.any_eq_true, Bool.and_eq_true] at h ⊢
  obtain ⟨eB, hB, hr, eA, hA, hr', k, hk, hlk⟩ := h
  refine ⟨F eB, List.mem_map_of_mem hB, by rw [hK.route]; exact hr, F eA,
    List.mem_map_of_mem hA, by rw [hK.route]; exact hr', k, hk, ?_⟩
  exact hL eB eA (hl _ hB) (hl _ hA) k 0 (Or.inl rfl) (Or.inl hr) hlk

/-- **The template checks carry over along a map that keeps the shape and the used links.** -/
theorem checksB_map (hK : KeepsShape F) (hT : checksB T = true) :
    checksB (fun b f l => (T b f l).map F) = true := by
  unfold checksB
  rw [Bool.and_eq_true]
  constructor
  · refine (allBool_iff _).mpr fun b => (allBool_iff _).mpr fun f => (allBool_iff _).mpr
      fun l => ?_
    have h := checks_template hT b f l
    unfold templateB at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [nodupB_map hK]
      exact h.1.1.1.1.1
    · exact walkB_map hP hL hK f [] (T b f l) (by simp) (hP b f l) h.1.1.1.1.2
    · simpa only [List.all_map, Function.comp_def, hK.x] using h.1.1.1.2
    · simpa only [List.all_map, Function.comp_def, hK.x] using h.1.1.2
    · cases l
      · rfl
      · have hb : bridgeB (T b f true) = true := by simpa using h.1.2
        simpa using bridgeB_map hP hL hK (T b f true) (hP b f true) hb
    · simpa only [List.isEmpty_map] using h.2
  · refine (allBool_iff _).mpr fun b => (allBool_iff _).mpr fun f => (allBool_iff _).mpr
      fun b' => (allBool_iff _).mpr fun l' => ?_
    dsimp only
    rw [adjB_map hK]
    exact checks_adj hT b f b' l'

end MapChecks

theorem headFix_keeps : KeepsShape headFix where
  x e := by unfold headFix; split_ifs <;> rfl
  y e := by unfold headFix; split_ifs <;> rfl
  z e := by unfold headFix; split_ifs <;> rfl
  route e := by unfold headFix; split_ifs <;> rfl
  pd e := by unfold headFix; split_ifs <;> rfl
  prev e := by unfold headFix; split_ifs <;> rfl

/-- `headFix` changes no face code but `zm` (index `4`). -/
theorem headFix_code (e : Entry) (j : ℕ) (hj : j ≠ 4) : (headFix e).code j = e.code j := by
  unfold headFix
  split_ifs
  · match j, hj with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, h => exact absurd rfl h
    | n + 5, _ => rfl
  · rfl

/-- The head is in every first-column template. -/
theorem head_mem : ∀ b l : Bool, headEntry ∈ branchTemplates b true l := fun b l =>
  List.mem_of_getElem? (show (branchTemplates b true l)[214 + (if l then 2 else 0)]? =
    some headEntry by cases b <;> cases l <;> decide +kernel)

/-- **Coordinate bounds of every branch-template entry.** -/
theorem branchTemplates_bounds : ∀ b f l : Bool, ∀ e ∈ branchTemplates b f l,
    -41 ≤ e.x ∧ e.x ≤ 32 ∧ -39 ≤ e.y ∧ e.y ≤ 25 ∧ -1 ≤ e.z ∧ e.z ≤ 18 ∧ e.z ≠ -14 ∧
      (e.x = -41 → e.y = -39 → e = headEntry) := by
  decide +kernel

/-- The links the checks use are kept by `headFix`. -/
theorem headFix_link (e e' : Entry) (he : ∃ b f l, e ∈ tdnTemplates b f l)
    (he' : ∃ b f l, e' ∈ tdnTemplates b f l) (k : ℕ) (s : ℤ) (hs : s = 0 ∨ s = 32)
    (hk : e.route = true ∨ k = e.pd) (h : linkB e e' k s = true) :
    linkB (headFix e) (headFix e') k s = true := by
  have hB : ∀ e, (∃ b f l, e ∈ tdnTemplates b f l) →
      -41 ≤ e.x ∧ (e.x = -41 → e.y = -39 → headFix e = headEntry) := by
    rintro e ⟨b, f, l, hm⟩
    have := branchTemplates_bounds b f l (headFix e) (List.mem_map_of_mem hm)
    rw [headFix_keeps.x, headFix_keeps.y] at this
    exact ⟨this.1, this.2.2.2.2.2.2.2⟩
  rw [linkB_iff] at h ⊢
  obtain ⟨hk6, hx, hy, hz, hc0, hc⟩ := h
  rw [headFix_keeps.x, headFix_keeps.x, headFix_keeps.y, headFix_keeps.y, headFix_keeps.z,
    headFix_keeps.z]
  -- the code of `e` across `k`
  have hck : (headFix e).code k = e.code k := by
    by_cases h4 : k = 4
    · subst h4
      by_cases hH : e.x = -41 ∧ e.y = -39
      · have hE := (hB e he).2 hH.1 hH.2
        have hpd : e.pd = 3 := by rw [← headFix_keeps.pd, hE] <;> rfl
        have hr : e.route = false := by rw [← headFix_keeps.route, hE] <;> rfl
        rcases hk with hk | hk
        · rw [hr] at hk; exact absurd hk (by decide)
        · omega
      · unfold headFix
        rw [if_neg (fun h => hH ⟨h.1, h.2.1⟩)]
    · exact headFix_code e k h4
  -- the code of `e'` across `opp k`
  have hck' : (headFix e').code (opp k) = e'.code (opp k) := by
    by_cases h5 : k = 5
    · subst h5
      by_cases hH : e'.x = -41 ∧ e'.y = -39
      · exfalso
        have hE' := (hB e' he').2 hH.1 hH.2
        have hz' : e'.z = 7 := by rw [← headFix_keeps.z, hE'] <;> rfl
        have d1 : dx 5 = 0 := rfl
        have d2 : dy 5 = 0 := rfl
        have d3 : dz 5 = 1 := rfl
        have hlo := (hB e he).1
        have hex : e.x = -41 := by rcases hs with rfl | rfl <;> omega
        have hE := (hB e he).2 hex (by omega)
        have hz7 : e.z = 7 := by rw [← headFix_keeps.z, hE] <;> rfl
        omega
      · show (headFix e').code 4 = e'.code 4
        unfold headFix
        rw [if_neg (fun h => hH ⟨h.1, h.2.1⟩)]
    · apply headFix_code
      intro h4
      apply h5
      interval_cases k <;> simp_all [opp]
  exact ⟨hk6, hx, hy, hz, by rw [hck]; exact hc0, by rw [hck, hck']; exact hc⟩

/-- The eight template checks hold for the branch-head templates: carried over from the
committed `Tile.Construction.Seed.ColumnsTdn.templates_checks` along `headFix`. -/
theorem branchTemplates_checks : checksB branchTemplates = true :=
  checksB_map (F := headFix) (T := tdnTemplates) (P := fun e => ∃ b f l, e ∈ tdnTemplates b f l)
    (fun b f l e he => ⟨b, f, l, he⟩) headFix_link headFix_keeps
        Tile.Construction.Seed.ColumnsTdn.templates_checks

end Tile.Construction.Seed.MacroSeedBranch



end

-- source: Tile.Construction.Native.RotationEquivariance
section

set_option autoImplicit false

namespace Tile.Construction.Native

open Geometry

open Tile.ATAM

namespace QT

end QT

open QT

section Composition

variable {PortState : Type*}

/-- The zero turn fixes every tile. -/
@[simp] theorem rotateTile_zero (tile : TileType 3 PortState) :
    rotateTile .zero tile = tile := by
  funext e
  rcases e with ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;> rfl

end Composition

variable {Label : Type*} [DecidableEq Label]

namespace RotatedCertificates

variable {S : System 3 Label}

variable [DecidableEq (Position 3)]

end RotatedCertificates

end Tile.Construction.Native



end

-- source: Tile.Simulation.PlatformIndex
section

namespace Tile

namespace Simulation

open ATAM

universe v

variable {d : ℕ} {Label : Type v} [DecidableEq Label]

namespace PlatformTileIndex

variable {platform : TilePlatform d Label}

@[simp]
theorem tileOf_idOf (index : PlatformTileIndex platform)
    {tile : TileType d (GluePort Label)} (htile : tile ∈ platform.tileSet) :
    index.tileOf (index.idOf tile htile) = tile :=
  Fintype.choose_spec (fun i => index.tileOf i = tile)
    (index.existsUnique_tileOf htile)

end PlatformTileIndex

end Simulation

end Tile



end

-- source: Tile.Simulation.ProgramData
section

namespace Tile

namespace Blocks

namespace Representation

end Representation

end Blocks

namespace Simulation

open ATAM

universe v

namespace SeedPlacementCode

end SeedPlacementCode

namespace ProgramData

variable {d : ℕ} {Label : Type v} [DecidableEq Label]
  {platform : TilePlatform d Label}

/-- In a list whose images under `f` are pairwise distinct, searching for the
first element with a given image finds exactly the element that has it. -/
theorem find?_eq_of_mem_of_nodup {α β : Type*} [DecidableEq β]
    (f : α → β) : ∀ (l : List α) (a : α), a ∈ l → (l.map f).Nodup →
      l.find? (fun e => decide (f e = f a)) = some a := by
  intro l
  induction l with
  | nil => intro a hmem _; exact absurd hmem (by simp)
  | cons head tail ih =>
      intro a hmem hnodup
      rw [List.map_cons, List.nodup_cons] at hnodup
      by_cases hhead : f head = f a
      · rw [List.find?_cons_of_pos (by simpa using hhead)]
        rcases List.mem_cons.mp hmem with rfl | htail
        · rfl
        · exact absurd (List.mem_map.mpr ⟨a, htail, hhead.symm⟩) hnodup.1
      · rw [List.find?_cons_of_neg (by simpa using hhead)]
        rcases List.mem_cons.mp hmem with rfl | htail
        · exact absurd rfl hhead
        · exact ih a htail hnodup.2

/-- Occupancy for a listed placement.  `decodeSeed` takes the *first* placement
whose position matches, so a listed placement is honoured exactly when no
earlier placement claims its cell.  Position `Nodup` is the usual way to supply
that, and it is what a seed manifest has to prove anyway. -/
theorem decodeSeed_eq_of_mem_of_nodup {program : ProgramData}
    {index : PlatformTileIndex platform} {entry : SeedPlacementCode}
    (hmem : entry ∈ program.seed)
    (hnodup : (program.seed.map fun e => e.position (d := d)).Nodup) :
    program.decodeSeed index (entry.position d) =
      some (index.decodeTileId entry.tileId) := by
  simp only [decodeSeed]
  rw [find?_eq_of_mem_of_nodup (fun e => e.position (d := d)) program.seed entry
    hmem hnodup]

end ProgramData

namespace PlatformTileIndex

variable {d : ℕ} {Label : Type v} [DecidableEq Label]
  {platform : TilePlatform d Label}

end PlatformTileIndex

namespace ProgramData

variable {d : ℕ} {Label : Type v} [DecidableEq Label]
  {platform : TilePlatform d Label}

end ProgramData

end Simulation

end Tile



end

-- source: Tile.Construction.Chain.RetentionHome
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionHome

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Model.Scale (Pt rot rot1)

section Interfaces

variable {SL TL : Type*} [DecidableEq SL] [DecidableEq TL] {n : ℕ}
  (S : System 3 SL)
  (R : Representation 3 2 (Tile.Construction.Model.Repr.blockScale n)
    (TileType 3 (GluePort SL)) (TileType 2 (GluePort TL)))
  (slice : SliceEmbedding 2 3) (tpl : PassTemplates n)

variable {S R slice tpl}

end Interfaces

/-- `c = 34h + 340`. -/
theorem scale_eq (n : ℕ) : (Tile.Construction.Model.Scale.scaleR5 n : ℤ) = 34 * hz n + 340 := by
  have hc := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.1
  unfold hz
  rw [hc]
  push_cast
  ring

end Tile.Construction.Chain.RetentionHome



end

-- source: Tile.Construction.Chain.RetentionCommit
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionCommit

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Chain.RetentionHome

open Tile.Construction.Model.Scale (Pt rot rot1)

/-- `c = 2H`. -/
theorem scale_eq_two_half (n : ℕ) :
    (Tile.Construction.Model.Scale.scaleR5 n : ℤ) = 2 *
        Tile.Construction.Model.Repr.halfScale n := by
  rw [scale_eq, halfScale_eq]; ring

end Tile.Construction.Chain.RetentionCommit



end

-- source: Tile.Construction.Chain.RetentionSeedLayout
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionSeedLayout

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Chain.RetentionHome Tile.Construction.Chain.RetentionCommit

open Tile.ATAM.R5Service

open Tile.Construction.Model.Scale (Pt)

/-- `H ≥ 32L + 671`, from `c ≥ 64L + 1342` (`scaleR5_closed_form`). -/
theorem half_ge_width (n : ℕ) : 32 * Lz n + 671 ≤ Tile.Construction.Model.Repr.halfScale n := by
  have h3 := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.2.1
  have hc := scale_eq_two_half n
  unfold Lz
  omega

variable {SL : Type} [DecidableEq SL]

end Tile.Construction.Chain.RetentionSeedLayout



end

-- source: Tile.Construction.Seed.MacroSeedLane
section

set_option autoImplicit false

namespace Tile.Construction.Seed.MacroSeedLane

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.ATAM.R5Service (Macro Side Edge Tile3)

open Tile.Construction.Seed.Columns (Entry Templates seedManifest mem_seedManifest cellPos)

open Tile.Construction.Seed.MacroSeedBranch

open Tile.Construction.Seed.MacroSeedCensus (rho laneX laneY lanePath trunk seedRel)

open Tile.Construction.Seed.LaneVacant (resCol resEnd ResCell NeighbourResidue)

open Tile.Construction.Chain.RetentionCommit (InCube at_ dirOf)

open Tile.Construction.Chain.RetentionHome (Lz vec)

open Tile.Construction.Model.ServiceInstallLayout (rotSide)

open Tile.Construction.Model.Scale (Pt)

theorem laneY_eq (n : ℕ) : laneY n = Tile.Construction.Model.Repr.halfScale n + 58 := by
  have hH := Tile.Construction.Chain.RetentionHome.halfScale_eq n
  have hc := Tile.Construction.Chain.RetentionHome.scale_eq n
  have ha : (Tile.Construction.Model.Scale.radiusR5 n : ℤ) = 17 *
      Tile.Construction.Chain.RetentionHome.hz n + 57 := by
    have := (Tile.Construction.Model.Scale.scaleR5_closed_form n).1
    unfold Tile.Construction.Chain.RetentionHome.hz; omega
  unfold laneY; omega

theorem laneX_eq (n : ℕ) : laneX n = -(32 * Lz n) - 58 := by
  unfold laneX Lz; ring

theorem half_ge (n : ℕ) : 32 * Lz n + 671 ≤ Tile.Construction.Model.Repr.halfScale n :=
  Tile.Construction.Chain.RetentionSeedLayout.half_ge_width n

theorem Lz_nonneg (n : ℕ) : 0 ≤ Lz n := by unfold Lz; positivity

variable {SL : Type} [DecidableEq SL]

open Tile.Construction.Model.ServiceInstallLayout (slice Payload)

open Tile.Construction.Model.Witness (R5CodeData)

variable {L : Type} [DecidableEq L] {platform : TilePlatform 3 L}
  {index : PlatformTileIndex platform} {code : CanonicalTargetCode 2} {hcode : code.Valid}

end Tile.Construction.Seed.MacroSeedLane



end

-- source: Tile.Construction.Seed.MacroSeedProgram
section

set_option autoImplicit false

namespace Tile.Construction.Seed.MacroSeedProgram

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Seed.MacroSeedDecode (placeR5 SeedCentreCensus)

open Tile.Construction.Seed.MacroSeedCensus (seedRel)

open Tile.Construction.Seed.MacroSeedBranch (branchTemplates branchTemplates_bounds)

open Tile.Construction.Seed.MacroSeedLane

open Tile.Construction.Model.ServiceInstallLayout (slice)

theorem position_posCode (p : Position 3) (t : ℕ) :
    (⟨posCode p, t⟩ : SeedPlacementCode).position 3 = p := by
  funext i
  fin_cases i <;> rfl

variable {L : Type} [DecidableEq L] {platform : TilePlatform 3 L}
  {index : PlatformTileIndex platform} {code : CanonicalTargetCode 2} {hcode : code.Valid}

end Tile.Construction.Seed.MacroSeedProgram



end

-- source: Tile.Construction.Seed.MacroSeedValid
section

set_option autoImplicit false

namespace Tile.Construction.Seed.MacroSeedValid

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSeed Tile.Simulation

open Tile.Construction.Seed.Columns (Entry physics dirOf dirIndex opp dx dy dz decodePort seedManifest mem_seedManifest cellPos colCell colTemplate)

open Tile.Construction.Seed.MacroSeedGlue (moveCell movedM move mapTile Reach)

open Tile.Construction.Seed.MacroSeedCensus (pos rho trunk lanePath laneX laneY)

open Tile.Construction.Seed.MacroSeedLane (resOrigin laneY_eq laneX_eq half_ge Lz_nonneg)

open Tile.Construction.Seed.MacroSeedProgram (seedRelM r5SeedList r5Program posCode position_posCode centreRel)

open Tile.Construction.Seed.MacroSeedDecode (placeR5)

open Tile.Construction.Seed.MacroSeedBranch (branchTemplates branchTemplates_checks branchTemplates_bounds headEntry head_mem)

open Tile.Construction.Chain.RetentionHome (Lz)

theorem pos_ext {a b c a' b' c' : ℤ} (ha : a = a') (hb : b = b') (hc : c = c') :
    pos a b c = pos a' b' c' := by
  subst ha hb hc; rfl

theorem pos_inj {a b c a' b' c' : ℤ} (h : pos a b c = pos a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using congrFun h 0
  · simpa using congrFun h 1
  · simpa using congrFun h 2

theorem centreRel_eq : centreRel = pos 0 0 (-14) := by
  funext i; fin_cases i <;> rfl

theorem step_eq {k : ℕ} (hk : k < 6) (x y z : ℤ) :
    Position.translate (dirOf k).step (pos x y z) = pos (x + dx k) (y + dy k) (z + dz k) := by
  rw [Tile.Construction.Seed.Columns.step_dirOf hk]
  funext i
  fin_cases i <;> simp [Position.translate, Tile.Construction.Seed.Columns.pos] <;> ring

theorem step1 (x y z : ℤ) : Position.translate (dirOf 1).step (pos x y z) = pos (x + 1) y z := by
  rw [step_eq (by norm_num)]; exact pos_ext rfl (add_zero y) (add_zero z)

theorem step2 (x y z : ℤ) : Position.translate (dirOf 2).step (pos x y z) = pos x (y - 1) z := by
  rw [step_eq (by norm_num)]; exact pos_ext (add_zero x) (by show y + -1 = y - 1; ring) (add_zero z)

theorem step3 (x y z : ℤ) : Position.translate (dirOf 3).step (pos x y z) = pos x (y + 1) z := by
  rw [step_eq (by norm_num)]; exact pos_ext (add_zero x) rfl (add_zero z)

theorem step4 (x y z : ℤ) : Position.translate (dirOf 4).step (pos x y z) = pos x y (z - 1) := by
  rw [step_eq (by norm_num)]; exact pos_ext (add_zero x) (add_zero y) (by show z + -1 = z - 1; ring)

theorem step5 (x y z : ℤ) : Position.translate (dirOf 5).step (pos x y z) = pos x y (z + 1) := by
  rw [step_eq (by norm_num)]; exact pos_ext (add_zero x) (add_zero y) rfl

theorem qt_zero : qt 0 = .zero := rfl

theorem rho_eq (k : Fin 4) (p : Position 3) : rho k p = (qt k).rotatePosition p := by
  fin_cases k <;> funext i <;> fin_cases i <;> rfl

theorem rho_zero (p : Position 3) : rho 0 p = p := by
  funext i; fin_cases i <;> rfl

theorem rho_injective (k : Fin 4) : Function.Injective (rho k) := by
  intro p q h
  rw [rho_eq, rho_eq] at h
  exact (qt k).rotatePosition_injective h

theorem rotate_axis (q : QuarterTurn) (z : ℤ) : q.rotatePosition (pos 0 0 z) = pos 0 0 z := by
  cases q <;> funext i <;> fin_cases i <;> simp [QuarterTurn.rotatePosition]

theorem placeR5_eq_translate (n : ℕ) (y₀ : Position 2) (r : Position 3) :
    placeR5 n y₀ r = Position.translate (vOff n y₀) r := by
  funext i
  simp only [vOff, placeR5, Position.translate_apply, Pi.zero_apply, add_zero]
  ring

theorem placeR5_injective (n : ℕ) (y₀ : Position 2) : Function.Injective (placeR5 n y₀) := by
  intro p q h
  rw [placeR5_eq_translate, placeR5_eq_translate] at h
  exact add_left_cancel h

theorem move_eq (n : ℕ) (y₀ : Position 2) (k : Fin 4) (p : Position 3) :
    move (qt k) (vOff n y₀) p = placeR5 n y₀ (rho k p) := by
  rw [placeR5_eq_translate, rho_eq]; rfl

theorem move_zero_eq (n : ℕ) (y₀ : Position 2) (p : Position 3) :
    move .zero (vOff n y₀) p = placeR5 n y₀ p := by
  rw [show QuarterTurn.zero = qt 0 from rfl, move_eq, rho_zero]

theorem trunkT_17 (mask : Fin 4 → Bool) : trunkT mask 17 = hubE mask := if_pos rfl

theorem trunkT_code5 (mask : Fin 4 → Bool) (j : ℕ) : (trunkT mask j).code 5 = 5 := by
  unfold trunkT; split <;> rfl

theorem trunkT_of_ne (mask : Fin 4 → Bool) {j : ℕ} (h : j ≠ 17) : trunkT mask j = trunkE := by
  unfold trunkT; rw [if_neg h]

theorem northT_code2 (n j : ℕ) : (northT n j).code 2 = 4 := by
  unfold northT; split <;> rfl

theorem westT_code1 (n j : ℕ) : (westT n j).code 1 = 1 := by
  unfold westT; split <;> rfl

theorem centreM_pos (mask : Fin 4 → Bool) :
    (centreM mask).map SeedCell.position = centreRel :: trunk := by
  simp only [centreM, List.map_cons, List.map_map]; rfl

theorem laneM_pos (n : ℕ) : (laneM n).map SeedCell.position = lanePath n := by
  simp only [laneM, lanePath, List.map_append, List.map_map]; rfl

theorem pieceM_pos (n : ℕ) (w : List Bool) :
    (pieceM n w).map SeedCell.position = lanePath n ++ resPos n w := by
  simp only [pieceM, List.map_append, laneM_pos]

theorem movedM_pos {α β : Type} [DecidableEq α] [DecidableEq β] (k : QuarterTurn)
    (v : Position 3) (f : α → β) (M : Manifest 3 α) :
    (movedM k v f M).map SeedCell.position = (M.map SeedCell.position).map (move k v) := by
  simp only [movedM, List.map_map]; rfl

theorem mem_lanePath {n : ℕ} {q : Position 3} (hq : q ∈ lanePath n) :
    (∃ j : ℕ, (j : ℤ) < laneY n ∧ q = pos 0 ((j : ℤ) + 1) (-32)) ∨
    (∃ j : ℕ, (j : ℤ) < -laneX n ∧ q = pos (-((j : ℤ) + 1)) (laneY n) (-32)) ∨
    (∃ j : ℕ, j < 38 ∧ q = pos (laneX n) (laneY n) (-31 + (j : ℤ))) := by
  unfold lanePath at hq
  rcases List.mem_append.mp hq with hq | hq
  · rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
      exact Or.inl ⟨j, by have := List.mem_range.mp hj; omega, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
      exact Or.inr (Or.inl ⟨j, by have := List.mem_range.mp hj; omega, rfl⟩)
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
    exact Or.inr (Or.inr ⟨j, List.mem_range.mp hj, rfl⟩)

theorem res_coords {n : ℕ} {w : List Bool} {q : Position 3} (hq : q ∈ resPos n w) :
    ∃ i < w.length, ∃ e ∈ colTemplate branchTemplates w i,
      q 0 = -(32 * Lz n + 17) + (32 * (i : ℤ) + e.x) ∧
        q 1 = Tile.Construction.Model.Repr.halfScale n + 97 + e.y ∧ q 2 = e.z := by
  obtain ⟨cell, hc, rfl⟩ := List.mem_map.mp hq
  obtain ⟨i, hi, e, he, rfl⟩ := mem_seedManifest.mp hc
  refine ⟨i, hi, e, he, ?_, ?_, ?_⟩ <;>
    simp [Tile.Construction.Seed.Columns.colCell, cellPos, resOrigin,
        Tile.Construction.Seed.Columns.pos, Tile.Construction.Seed.MacroSeedCensus.pos]

theorem laneY_pos (n : ℕ) : 58 ≤ laneY n := by
  have := half_ge n; have := Lz_nonneg n; rw [laneY_eq]; omega

theorem laneX_neg (n : ℕ) : laneX n ≤ -58 := by
  have := Lz_nonneg n; rw [laneX_eq]; omega

/-- **The side-`S` cells lie in the quadrant `x ≤ 0 < y`.** -/
theorem side0 (n : ℕ) {w : List Bool} (hlen : w.length =
    Tile.Construction.Model.Scale.wordLengthR5 n)
    {q : Position 3} (hq : q ∈ lanePath n ++ resPos n w) : q 0 ≤ 0 ∧ 1 ≤ q 1 := by
  have hY := laneY_pos n
  have hX := laneX_neg n
  rcases List.mem_append.mp hq with hq | hq
  · rcases mem_lanePath hq with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ <;>
      simp [Tile.Construction.Seed.MacroSeedCensus.pos] <;> omega
  · obtain ⟨i, hi, e, he, h0, h1, -⟩ := res_coords hq
    have hb := branchTemplates_bounds _ _ _ e he
    have hLw : (w.length : ℤ) = Lz n := by rw [hlen]; rfl
    have hi' : (i : ℤ) + 1 ≤ Lz n := by omega
    have hw := half_ge n
    have hL := Lz_nonneg n
    rw [h0, h1]
    omega

theorem lanePath_nodup (n : ℕ) : (lanePath n).Nodup := by
  unfold lanePath
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · refine List.Nodup.map (fun a b h => ?_) List.nodup_range
    have := (pos_inj h).2.1; omega
  · refine List.Nodup.map (fun a b h => ?_) List.nodup_range
    have := (pos_inj h).1; omega
  · rintro a ha b hb rfl
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, -, h⟩ := List.mem_map.mp hb
    have := (pos_inj h).1; omega
  · refine List.Nodup.map (fun a b h => ?_) List.nodup_range
    have := (pos_inj h).2.2; omega
  · rintro a ha b hb rfl
    obtain ⟨j, -, h⟩ := List.mem_map.mp hb
    rcases List.mem_append.mp ha with ha | ha <;>
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha <;>
      have := (pos_inj h).2.2 <;> omega

/-- **The side-`S` positions are distinct**: lane segments, the residue columns, and the
riser against the residue (they meet in `(x, y)` only at the head, at `z = 7`). -/
theorem side_nodup (n : ℕ) (w : List Bool) :
    (lanePath n ++ resPos n w).Nodup := by
  rw [List.nodup_append]
  refine ⟨lanePath_nodup n,
    Tile.Construction.Seed.Columns.seedManifest_position_nodup branchTemplates_checks (resOrigin n)
        w, ?_⟩
  rintro a ha b hb rfl
  obtain ⟨i, hi, e, he, h0, h1, h2⟩ := res_coords hb
  have hbd := branchTemplates_bounds _ _ _ e he
  rcases mem_lanePath ha with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · simp [Tile.Construction.Seed.MacroSeedCensus.pos] at h2; omega
  · simp [Tile.Construction.Seed.MacroSeedCensus.pos] at h2; omega
  · simp [Tile.Construction.Seed.MacroSeedCensus.pos] at h0 h1 h2
    rw [laneX_eq] at h0
    rw [laneY_eq] at h1
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · have hx : e.x = -41 := by push_cast at h0; omega
      have hy : e.y = -39 := by omega
      have hhe := hbd.2.2.2.2.2.2.2 hx hy
      subst hhe
      simp [headEntry] at h2
      omega
    · have hlo := Tile.Construction.Seed.Columns.colTemplate_lo branchTemplates_checks w
        (by omega : i ≠ 0) e he
      have : (32 : ℤ) * i ≥ 32 := by exact_mod_cast (by omega : 32 * i ≥ 32)
      omega

theorem quad_rho (k : Fin 4) {q : Position 3} (h0 : q 0 ≤ 0) (h1 : 1 ≤ q 1) :
    Quad k (rho k q) := by
  fin_cases k <;> simp [Quad, rho] <;> omega

theorem quad_disj {k k' : Fin 4} (h : k ≠ k') {p : Position 3} (hk : Quad k p)
    (hk' : Quad k' p) : False := by
  fin_cases k <;> fin_cases k' <;> simp [Quad] at h hk hk' <;> omega

theorem quad_axis {k : Fin 4} {p : Position 3} (hk : Quad k p) (h0 : p 0 = 0) (h1 : p 1 = 0) :
    False := by
  fin_cases k <;> simp [Quad] at hk <;> omega

theorem seedRelM_eq (n : ℕ) (words : Fin 4 → List Bool) (mask : Fin 4 → Bool) :
    seedRelM n words mask = trunk ++ sides n words mask := rfl

theorem mem_sides {n : ℕ} {words : Fin 4 → List Bool} {mask : Fin 4 → Bool}
    (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n) {r : Position 3}
    (hr : r ∈ sides n words mask) : ∃ k, mask k = true ∧ Quad k r := by
  obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp hr
  by_cases hm : mask k = true
  · rw [if_pos hm] at hk
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hk
    obtain ⟨h0, h1⟩ := side0 n (hlen k) hq
    exact ⟨k, hm, quad_rho k h0 h1⟩
  · rw [if_neg hm] at hk; simp at hk

theorem trunk_axis {r : Position 3} (hr : r ∈ trunk) : r 0 = 0 ∧ r 1 = 0 ∧ r 2 ≤ -15 := by
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hr
  simp [Tile.Construction.Seed.MacroSeedCensus.pos]

/-- **The signed-frame cells are distinct**, for every `n`, mask and words of length `L`. -/
theorem rel_nodup (n : ℕ) (words : Fin 4 → List Bool) (mask : Fin 4 → Bool)
    (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n) :
    (centreRel :: seedRelM n words mask).Nodup := by
  rw [seedRelM_eq, List.nodup_cons, List.nodup_append]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hmem
    rcases List.mem_append.mp hmem with h | h
    · have := (trunk_axis h).2.2; rw [centreRel_eq] at this; simp at this
    · obtain ⟨k, -, hk⟩ := mem_sides hlen h
      rw [centreRel_eq] at hk
      exact quad_axis hk (by simp) (by simp)
  · refine List.Nodup.map (fun a b h => ?_) List.nodup_range
    have := (pos_inj h).2.2; omega
  · rw [List.nodup_flatMap]
    refine ⟨fun k _ => ?_, ?_⟩
    · split
      · exact (side_nodup n (words k)).map (rho_injective k)
      · exact List.nodup_nil
    · refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange 4)
      intro k k' _ _ hkk
      simp only [Function.onFun]
      intro p hp hp'
      have hsplit : ∀ k'' : Fin 4, p ∈ (if mask k'' then (lanePath n ++ resPos n (words k'')).map
          (rho k'') else []) → Quad k'' p := by
        intro k'' h
        by_cases hm : mask k'' = true
        · rw [if_pos hm] at h
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
          obtain ⟨h0, h1⟩ := side0 n (hlen k'') hq
          exact quad_rho k'' h0 h1
        · rw [if_neg hm] at h; simp at h
      exact quad_disj hkk (hsplit k hp) (hsplit k' hp')
  · intro a ha b hb hab
    subst hab
    obtain ⟨h0, h1, -⟩ := trunk_axis ha
    obtain ⟨k, -, hk⟩ := mem_sides hlen hb
    exact quad_axis hk h0 h1

/-- A bond across direction `k` between two coded tiles is a restricted positive edge. -/
theorem edgeE {A : RawAssembly 3 (GluePort ℕ)} {p q : Position 3} {e e' : Entry} {k : ℕ}
    (hk : k < 6) (hq : q = Position.translate (dirOf k).step p)
    (hp : A p = some e.tile) (hq' : A q = some e'.tile) (hne : e.code k ≠ 0)
    (heq : e.code k = e'.code (opp k)) :
    RestrictedEdge (Bonded physics.interactionLaw A) A.support p q := by
  subst hq
  refine ⟨by simp [Configuration.support, hp], by simp [Configuration.support, hq'], ?_⟩
  refine ⟨Face.based p (dirOf k), rfl, rfl, ?_⟩
  unfold PositiveBond faceStrength
  simp only [Face.based_cell, Face.based_neighbor, Face.based_direction, hp, hq']
  exact Tile.Construction.Seed.Columns.bond_pos hk hne heq

theorem reach_symm {β : Type} {law : Model.InteractionLaw β} {A : RawAssembly 3 β}
    {p q : Position 3} (h : Reach law A p q) : Reach law A q p :=
  Geometry.reflTransGen_symm_of_symm (fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩) h

section Centre

variable (mask : Fin 4 → Bool) (hC : ((centreM mask).map SeedCell.position).Nodup)

include hC

theorem rawC_seedc : (centreM mask).raw (pos 0 0 (-14)) = some seedcE.tile := by
  rw [← centreRel_eq]
  exact Manifest.raw_apply_of_mem_of_position_nodup (cell := ⟨centreRel, seedcE.tile⟩)
    List.mem_cons_self hC

theorem rawC_trunk {j : ℕ} (hj : j < 18) :
    (centreM mask).raw (pos 0 0 (-15 - (j : ℤ))) = some (trunkT mask j).tile :=
  Manifest.raw_apply_of_mem_of_position_nodup
    (cell := ⟨pos 0 0 (-15 - (j : ℤ)), (trunkT mask j).tile⟩)
    (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)) hC

/-- **The trunk and hub reach `SEEDC`.** -/
theorem centre_reach : ∀ j : ℕ, j < 18 →
    Reach physics.interactionLaw (centreM mask).raw (pos 0 0 (-15 - (j : ℤ))) (pos 0 0 (-14)) := by
  intro j
  induction j with
  | zero =>
      intro hj
      refine Relation.ReflTransGen.single (edgeE (k := 5) (by norm_num) ?_
        (rawC_trunk mask hC hj) (rawC_seedc mask hC) ?_ ?_)
      · rw [step5]; exact pos_ext rfl rfl (by norm_num)
      · rw [trunkT_code5]; norm_num
      · rw [trunkT_code5]; rfl
  | succ j ih =>
      intro hj
      refine Relation.ReflTransGen.head (edgeE (k := 5) (by norm_num) ?_
        (rawC_trunk mask hC hj) (rawC_trunk mask hC (j := j) (by omega)) ?_ ?_) (ih (by omega))
      · rw [step5]; exact pos_ext rfl rfl (by push_cast; ring)
      · rw [trunkT_code5]; norm_num
      · rw [trunkT_code5, trunkT_of_ne mask (by omega)]; rfl

end Centre

section Piece

variable (n : ℕ) (w : List Bool) (hP : ((pieceM n w).map SeedCell.position).Nodup)

include hP

theorem rawP_north {j : ℕ} (hj : (j : ℤ) < laneY n) :
    (pieceM n w).raw (pos 0 ((j : ℤ) + 1) (-32)) = some (northT n j).tile :=
  Manifest.raw_apply_of_mem_of_position_nodup (cell := northCell n j)
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩)))) hP

theorem rawP_west {j : ℕ} (hj : (j : ℤ) < -laneX n) :
    (pieceM n w).raw (pos (-((j : ℤ) + 1)) (laneY n) (-32)) = some (westT n j).tile :=
  Manifest.raw_apply_of_mem_of_position_nodup (cell := westCell n j)
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩)))) hP

theorem rawP_riser {j : ℕ} (hj : j < 38) :
    (pieceM n w).raw (pos (laneX n) (laneY n) (-31 + (j : ℤ))) = some riserE.tile :=
  Manifest.raw_apply_of_mem_of_position_nodup (cell := riserCell n j)
    (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))) hP

theorem rawP_res {c : SeedCell 3 ℕ} (hc : c ∈ resM n w) :
    (pieceM n w).raw c.position = some c.tile :=
  Manifest.raw_apply_of_mem_of_position_nodup (List.mem_append_right _ hc) hP

theorem north_reach : ∀ j : ℕ, (j : ℤ) < laneY n →
    Reach physics.interactionLaw (pieceM n w).raw (pos 0 ((j : ℤ) + 1) (-32)) lane1 := by
  intro j
  induction j with
  | zero => intro _; simp only [Nat.cast_zero, zero_add]; exact Relation.ReflTransGen.refl
  | succ j ih =>
      intro hj
      refine Relation.ReflTransGen.head (edgeE (k := 2) (by norm_num) ?_
        (rawP_north n w hP hj) (rawP_north n w hP (j := j) (by omega)) ?_ ?_) (ih (by omega))
      · rw [step2]; exact pos_ext rfl (by push_cast; ring) rfl
      · rw [northT_code2]; norm_num
      · rw [northT_code2, northT, if_neg (by push_cast at hj ⊢; omega)]; rfl

theorem west_reach : ∀ j : ℕ, (j : ℤ) < -laneX n →
    Reach physics.interactionLaw (pieceM n w).raw (pos (-((j : ℤ) + 1)) (laneY n) (-32)) lane1 := by
  have hY := laneY_pos n
  obtain ⟨j0, hj0⟩ : ∃ j0 : ℕ, (j0 : ℤ) + 1 = laneY n := ⟨(laneY n - 1).toNat, by omega⟩
  intro j
  induction j with
  | zero =>
      intro hj
      have hturn := rawP_north n w hP (j := j0) (by omega)
      rw [hj0] at hturn
      refine Relation.ReflTransGen.head (edgeE (k := 1) (by norm_num) ?_
        (rawP_west n w hP hj) hturn ?_ ?_) ?_
      · rw [step1]; exact pos_ext (by norm_num) rfl rfl
      · rw [westT_code1]; norm_num
      · rw [westT_code1, northT, if_pos hj0]; rfl
      · have := north_reach n w hP j0 (by omega)
        rwa [hj0] at this
  | succ j ih =>
      intro hj
      refine Relation.ReflTransGen.head (edgeE (k := 1) (by norm_num) ?_
        (rawP_west n w hP hj) (rawP_west n w hP (j := j) (by omega)) ?_ ?_) (ih (by omega))
      · rw [step1]; exact pos_ext (by push_cast; ring) rfl rfl
      · rw [westT_code1]; norm_num
      · rw [westT_code1, westT, if_neg (by push_cast at hj ⊢; omega)]; rfl

theorem riser_reach : ∀ j : ℕ, j < 38 →
    Reach physics.interactionLaw (pieceM n w).raw (pos (laneX n) (laneY n) (-31 + (j : ℤ)))
        lane1 := by
  have hX := laneX_neg n
  obtain ⟨j1, hj1⟩ : ∃ j1 : ℕ, (j1 : ℤ) + 1 = -laneX n := ⟨(-laneX n - 1).toNat, by omega⟩
  intro j
  induction j with
  | zero =>
      intro hj
      have hcorner := rawP_west n w hP (j := j1) (by omega)
      rw [show pos (-((j1 : ℤ) + 1)) (laneY n) (-32) = pos (laneX n) (laneY n) (-32) from
        pos_ext (by omega) rfl rfl] at hcorner
      refine Relation.ReflTransGen.head (edgeE (k := 4) (by norm_num) ?_
        (rawP_riser n w hP hj) hcorner ?_ ?_) ?_
      · rw [step4]; exact pos_ext rfl rfl (by norm_num)
      · decide
      · rw [westT, if_pos hj1]; rfl
      · have := west_reach n w hP j1 (by omega)
        rwa [show pos (-((j1 : ℤ) + 1)) (laneY n) (-32) = pos (laneX n) (laneY n) (-32) from
          pos_ext (by omega) rfl rfl] at this
  | succ j ih =>
      intro hj
      refine Relation.ReflTransGen.head (edgeE (k := 4) (by norm_num) ?_
        (rawP_riser n w hP hj) (rawP_riser n w hP (j := j) (by omega)) (by decide) rfl)
        (ih (by omega))
      rw [step4]; exact pos_ext rfl rfl (by push_cast; ring)

omit hP in
/-- The branch head sits at `(Xb, Yb, 7)`, just above the riser top. -/
theorem head_pos : cellPos (resOrigin n) 0 headEntry = pos (laneX n) (laneY n) 7 := by
  funext i
  fin_cases i <;>
    simp [cellPos, resOrigin, Tile.Construction.Seed.Columns.pos,
        Tile.Construction.Seed.MacroSeedCensus.pos, headEntry, laneX_eq,
      laneY_eq] <;> ring

omit hP in
theorem head_mem_col : headEntry ∈ colTemplate branchTemplates w 0 := by
  show headEntry ∈ branchTemplates _ true _
  exact head_mem _ _

omit hP in
theorem w_ne_nil (hlen : w.length = Tile.Construction.Model.Scale.wordLengthR5 n) : w ≠ [] := by
  intro h
  rw [h] at hlen
  simp [Tile.Construction.Model.Scale.wordLengthR5, Tile.Construction.Model.Scale.wordLength]
      at hlen

theorem head_reach (hlen : w.length = Tile.Construction.Model.Scale.wordLengthR5 n) :
    Reach physics.interactionLaw (pieceM n w).raw (cellPos (resOrigin n) 0 headEntry) lane1 := by
  have hw := w_ne_nil n w hlen
  have hL : 0 < w.length := List.length_pos_iff.mpr hw
  have hhead := rawP_res n w hP (c := colCell (resOrigin n) 0 headEntry)
    (mem_seedManifest.mpr ⟨0, hL, headEntry, head_mem_col w, rfl⟩)
  change (pieceM n w).raw (cellPos (resOrigin n) 0 headEntry) = some headEntry.tile at hhead
  have htop := rawP_riser n w hP (j := 37) (by norm_num)
  rw [head_pos n] at hhead ⊢
  refine Relation.ReflTransGen.head (edgeE (k := 4) (by norm_num) ?_ hhead htop (by decide) rfl)
    (riser_reach n w hP 37 (by norm_num))
  rw [step4]; exact pos_ext rfl rfl (by norm_num)

/-- **Every cell of a side-`S` piece reaches the lane root**, for every word of length `L`. -/
theorem piece_reach (hlen : w.length = Tile.Construction.Model.Scale.wordLengthR5 n) :
    ∀ c ∈ pieceM n w, Reach physics.interactionLaw (pieceM n w).raw c.position lane1 := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · have hq : c.position ∈ lanePath n := by
      rw [← laneM_pos]; exact List.mem_map.mpr ⟨c, hc, rfl⟩
    rcases mem_lanePath hq with ⟨j, hj, h⟩ | ⟨j, hj, h⟩ | ⟨j, hj, h⟩ <;> rw [h]
    · exact north_reach n w hP j hj
    · exact west_reach n w hP j hj
    · exact riser_reach n w hP j hj
  · have hw := w_ne_nil n w hlen
    have hL : 0 < w.length := List.length_pos_iff.mpr hw
    obtain ⟨i, hi, e, he, rfl⟩ := mem_seedManifest.mp hc
    have hsub : Configuration.IsSubconfiguration (resM n w).raw (pieceM n w).raw :=
      Tile.Construction.Seed.MacroSeedGlue.raw_isSub_of_subset
          (fun c hc => List.mem_append_right _ hc) hP
    have h1 := Tile.Construction.Seed.MacroSeedGlue.reach_mono hsub
      (Tile.Construction.Seed.Columns.reach_root branchTemplates_checks (resOrigin n) w hw hi he)
    have h2 := Tile.Construction.Seed.MacroSeedGlue.reach_mono hsub
      (Tile.Construction.Seed.Columns.reach_root branchTemplates_checks (resOrigin n) w hw hL
        (head_mem_col w))
    exact (reach_symm h1).trans (h2.trans (head_reach n w hP hlen))

end Piece

section Platform

variable {L : Type} [DecidableEq L]

variable (ι : ℕ × Fin 4 → L) (n : ℕ) (y₀ : Position 2) (mask : Fin 4 → Bool)
  (words : Fin 4 → List Bool)

/-- **The emitted positions are the placed `SEEDC` and `seedRelM` cells**, in order. -/
theorem fullM_pos :
    (fullM ι n y₀ mask words).map SeedCell.position =
      (centreRel :: seedRelM n words mask).map (placeR5 n y₀) := by
  rw [seedRelM_eq, ← List.cons_append, fullM, List.map_append, List.map_append, movedM_pos,
    centreM_pos, List.map_flatMap, List.map_flatMap]
  congr 1
  · exact List.map_congr_left (fun p _ => move_zero_eq n y₀ p)
  · congr 1
    funext k
    by_cases hm : mask k = true
    · rw [if_pos hm, if_pos hm, movedM_pos, pieceM_pos, List.map_map]
      exact List.map_congr_left (fun p _ => move_eq n y₀ k p)
    · rw [if_neg hm, if_neg hm]; rfl

variable {ι n y₀ mask words}

variable (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n)

include hlen

theorem fullM_nodup : ((fullM ι n y₀ mask words).map SeedCell.position).Nodup := by
  rw [fullM_pos]
  exact (rel_nodup n words mask hlen).map (placeR5_injective n y₀)

theorem centreM_nodup : ((centreM mask).map SeedCell.position).Nodup := by
  rw [centreM_pos]
  have h := rel_nodup n words mask hlen
  rw [seedRelM_eq, ← List.cons_append] at h
  exact (List.nodup_append.mp h).1

omit hlen in
theorem pieceM_nodup (w : List Bool) :
    ((pieceM n w).map SeedCell.position).Nodup := by
  rw [pieceM_pos]; exact side_nodup n w

omit [DecidableEq L] hlen in
theorem mem_fullM_centre {c : SeedCell 3 ℕ} (hc : c ∈ centreM mask) :
    moveCell .zero (vOff n y₀) (ι ∘ sideLabel 0) c ∈ fullM ι n y₀ mask words :=
  List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩)

omit [DecidableEq L] hlen in
theorem mem_fullM_side {k : Fin 4} (hm : mask k = true) {c : SeedCell 3 ℕ}
    (hc : c ∈ pieceM n (words k)) :
    moveCell (qt k) (vOff n y₀) (ι ∘ sideLabel k) c ∈ fullM ι n y₀ mask words :=
  List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨k, List.mem_finRange k, by rw [if_pos hm]; exact List.mem_map.mpr ⟨c, hc, rfl⟩⟩)

theorem fullM_sub_centre :
    Configuration.IsSubconfiguration
      (movedM .zero (vOff n y₀) (ι ∘ sideLabel 0) (centreM mask)).raw
      (fullM ι n y₀ mask words).raw :=
  Tile.Construction.Seed.MacroSeedGlue.raw_isSub_of_subset (fun _ hc => List.mem_append_left _ hc)
    (fullM_nodup hlen)

theorem fullM_sub_side {k : Fin 4} (hm : mask k = true) :
    Configuration.IsSubconfiguration
      (movedM (qt k) (vOff n y₀) (ι ∘ sideLabel k) (pieceM n (words k))).raw
      (fullM ι n y₀ mask words).raw := by
  refine Tile.Construction.Seed.MacroSeedGlue.raw_isSub_of_subset (fun c hc => ?_)
      (fullM_nodup hlen)
  obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
  exact mem_fullM_side hm hc0

theorem raw_fullM_moved {k : QuarterTurn} {f : ℕ → L} {c : SeedCell 3 ℕ}
    (hc : moveCell k (vOff n y₀) f c ∈ fullM ι n y₀ mask words) :
    (fullM ι n y₀ mask words).raw (move k (vOff n y₀) c.position) =
      some (mapTile f (rotateTile k c.tile)) :=
  Manifest.raw_apply_of_mem_of_position_nodup hc (fullM_nodup hlen)

end Platform

theorem rotateDirection_zero (d : Direction 3) : QuarterTurn.zero.rotateDirection d = d := by
  obtain ⟨a, s⟩ := d
  fin_cases a <;> cases s <;> rfl

theorem rotateTile_zero {α : Type} (t : TileType 3 α) : rotateTile .zero t = t := by
  funext d
  simp only [rotateTile]
  rw [show QuarterTurn.zero.inverse = .zero from rfl, rotateDirection_zero]

theorem hubDir_idx : ∀ k : Fin 4, dirIndex (hubDir k) = ![3, 0, 2, 1] k := by decide

theorem hubDir_idx_lt (k : Fin 4) : dirIndex (hubDir k) < 6 :=
    Tile.Construction.Seed.Columns.dirIndex_lt _

theorem hub_code {mask : Fin 4 → Bool} {k : Fin 4} (hm : mask k = true) :
    (hubE mask).code (dirIndex (hubDir k)) = dirIndex (hubDir k) + 1 := by
  rw [hubDir_idx]
  fin_cases k <;> simp_all [hubE, cE, Entry.code]

theorem lane1_move (k : Fin 4) (v : Position 3) :
    move (qt k) v (pos 0 1 (-32)) =
      Position.translate (hubDir k).step (move .zero v (pos 0 0 (-32))) := by
  have h1 : pos 0 1 (-32) = Position.translate (dirOf 3).step (pos 0 0 (-32)) := by
    rw [step3]; exact pos_ext rfl (by norm_num) rfl
  unfold move
  rw [h1, QuarterTurn.rotate_step, rotate_axis, rotate_axis, Position.translate_commute]

section Hub

variable {L : Type} [DecidableEq L] {G : GluePhysics L}

/-- A positive bond between two tiles with matching glue across `dir`. -/
theorem edgeL {A : RawAssembly 3 (GluePort L)} {p q : Position 3} {dir : Direction 3}
    {t u : PhysicalTile 3 L} {a : L} (hq : q = Position.translate dir.step p)
    (hp : A p = some t) (hq' : A q = some u) (ht : t dir = some a) (hu : u dir.opposite = some a)
    (hs : 0 < G.strength a) :
    RestrictedEdge (Bonded G.interactionLaw A) A.support p q := by
  subst hq
  refine ⟨by simp [Configuration.support, hp], by simp [Configuration.support, hq'], ?_⟩
  refine ⟨Face.based p dir, rfl, rfl, ?_⟩
  unfold PositiveBond faceStrength
  simp only [Face.based_cell, Face.based_neighbor, Face.based_direction, hp, hq']
  unfold bondStrength
  rw [ht, hu]
  simp [GluePhysics.interactionLaw, GluePhysics.bond, hs]

variable {ι : ℕ × Fin 4 → L} {n : ℕ} {y₀ : Position 2} {mask : Fin 4 → Bool}
  {words : Fin 4 → List Bool}

/-- **The hub bonds to the first lane cell of every active side.** -/
theorem hub_edge (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n)
    (hglue : ∀ a, 0 < G.strength (ι a)) {k : Fin 4} (hm : mask k = true) :
    RestrictedEdge (Bonded G.interactionLaw (fullM ι n y₀ mask words).raw)
      (fullM ι n y₀ mask words).raw.support
      (move .zero (vOff n y₀) (pos 0 0 (-32))) (move (qt k) (vOff n y₀) (pos 0 1 (-32))) := by
  have hhubc : (⟨pos 0 0 (-15 - ((17 : ℕ) : ℤ)), (trunkT mask 17).tile⟩ : SeedCell 3 ℕ) ∈
      centreM mask :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨17, List.mem_range.mpr (by norm_num), rfl⟩)
  have hhub := raw_fullM_moved hlen (mem_fullM_centre (ι := ι) (words := words) (y₀ := y₀) hhubc)
  rw [show pos 0 0 (-15 - ((17 : ℕ) : ℤ)) = pos 0 0 (-32) from pos_ext rfl rfl (by norm_num)]
    at hhub
  have hlanec : northCell n 0 ∈ pieceM n (words k) :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨0, List.mem_range.mpr (by have := laneY_pos n; omega), rfl⟩)))
  have hlane := raw_fullM_moved hlen (mem_fullM_side (ι := ι) (y₀ := y₀) hm hlanec)
  rw [show (northCell n 0).position = pos 0 1 (-32) from pos_ext rfl (by norm_num) rfl] at hlane
  refine edgeL (lane1_move k _) hhub hlane (a := ι (dirIndex (hubDir k), 0)) ?_ ?_ (hglue _)
  · -- the hub face
    simp only [mapTile, rotateTile_zero, trunkT_17, Entry.tile]
    rw [hub_code hm]
    simp [decodePort, sideLabel, hubDir_idx_lt k, qt_zero, rotateDirection_zero,
      Tile.Construction.Seed.Columns.dirOf_dirIndex]
  · -- the lane face
    simp only [mapTile, rotateTile, northCell]
    rw [QuarterTurn.rotateDirection_opposite, QuarterTurn.rotateDirection_inverse,
      Tile.Construction.Seed.Columns.opposite_dirOf (by norm_num)]
    show Option.map _ (decodePort ((northT n 0).code (dirIndex (dirOf (opp 3))))) = _
    rw [Tile.Construction.Seed.Columns.dirIndex_dirOf (by decide), show opp 3 = 2 from rfl,
        northT_code2]
    simp [decodePort, sideLabel]

end Hub

section Connect

variable {L : Type} [DecidableEq L] {G : GluePhysics L}
  {ι : ℕ × Fin 4 → L} {n : ℕ} {y₀ : Position 2} {mask : Fin 4 → Bool}
  {words : Fin 4 → List Bool}
  (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n)
  (hglue : ∀ a, 0 < G.strength (ι a))

include hlen hglue

theorem centre_reachW {c : SeedCell 3 ℕ} (hc : c ∈ centreM mask) :
    Reach G.interactionLaw (fullM ι n y₀ mask words).raw (move .zero (vOff n y₀) c.position)
      (rootW n y₀) := by
  have hC := centreM_nodup (mask := mask) hlen
  have hS : Reach physics.interactionLaw (centreM mask).raw c.position (pos 0 0 (-14)) := by
    rcases List.mem_cons.mp hc with rfl | hc
    · rw [centreRel_eq]
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
      exact centre_reach mask hC j (List.mem_range.mp hj)
  exact Tile.Construction.Seed.MacroSeedGlue.reach_mono (fullM_sub_centre hlen)
    (Tile.Construction.Seed.MacroSeedGlue.reach_move physics G (fun a => hglue _) .zero (vOff n y₀)
        _ hS)

theorem side_reachW {k : Fin 4} (hm : mask k = true) {c : SeedCell 3 ℕ}
    (hc : c ∈ pieceM n (words k)) :
    Reach G.interactionLaw (fullM ι n y₀ mask words).raw (move (qt k) (vOff n y₀) c.position)
      (rootW n y₀) := by
  have hP := pieceM_nodup (n := n) (words k)
  have h1 := Tile.Construction.Seed.MacroSeedGlue.reach_mono (fullM_sub_side hlen hm)
    (Tile.Construction.Seed.MacroSeedGlue.reach_move physics G (fun a => hglue _) (qt k) (vOff n y₀)
        _
      (piece_reach n (words k) hP (hlen k) c hc))
  have hhub : (⟨pos 0 0 (-15 - ((17 : ℕ) : ℤ)), (trunkT mask 17).tile⟩ : SeedCell 3 ℕ) ∈
      centreM mask :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨17, List.mem_range.mpr (by norm_num), rfl⟩)
  have h2 := centre_reachW (y₀ := y₀) hlen hglue hhub
  rw [show (⟨pos 0 0 (-15 - ((17 : ℕ) : ℤ)), (trunkT mask 17).tile⟩ : SeedCell 3 ℕ).position =
    pos 0 0 (-32) from pos_ext rfl rfl (by norm_num)] at h2
  exact h1.trans (Relation.ReflTransGen.head
    (let e := hub_edge (y₀ := y₀) hlen hglue hm; ⟨e.2.1, e.1, e.2.2.symm⟩) h2)

/-- **The emitted seed is binding-connected**, for every `n`, mask and words of length `L`. -/
theorem fullM_bindingConnected :
    BindingConnected G.interactionLaw (fullM ι n y₀ mask words).raw := by
  refine Tile.Construction.Seed.MacroSeedGlue.bindingConnected_of_reach_root (rootW n y₀)
      (fun p hp => ?_)
  rw [Manifest.support_raw] at hp
  simp only [Manifest.supportFinset, Finset.mem_coe, List.mem_toFinset, List.mem_map] at hp
  obtain ⟨c, hc, rfl⟩ := hp
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
    exact centre_reachW hlen hglue hc0
  · obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp hc
    by_cases hm : mask k = true
    · rw [if_pos hm] at hk
      obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hk
      exact side_reachW hlen hglue hm hc0
    · rw [if_neg hm] at hk; simp at hk

omit hglue in
theorem rootW_mem :
    rootW n y₀ ∈ (fullM ι n y₀ mask words).raw.support := by
  have h := raw_fullM_moved (ι := ι) (words := words) (mask := mask) (y₀ := y₀) hlen
    (mem_fullM_centre (c := ⟨centreRel, seedcE.tile⟩) List.mem_cons_self)
  rw [centreRel_eq] at h
  simp [Configuration.support, h]

end Connect

section Program

variable {L : Type} [DecidableEq L] {platform : TilePlatform 3 L}

theorem tidOf_some (index : PlatformTileIndex platform) {t : PhysicalTile 3 L}
    (h : t ∈ platform.tileSet) : tidOf index (some t) = (index.idOf t h : ℕ) := by
  simp only [tidOf, dif_pos h]

variable {index : PlatformTileIndex platform} {ι : ℕ × Fin 4 → L} {n : ℕ} {y₀ : Position 2}
  {mask : Fin 4 → Bool} {words : Fin 4 → List Bool}

theorem r5ValidProgram_seed (scalePred : ℕ) (decoder : List (Option ℕ)) :
    (r5ValidProgram scalePred decoder index ι n y₀ mask words).seed =
      (centreRel :: seedRelM n words mask).map
        (fun r => (⟨posCode (placeR5 n y₀ r), r5Tid index ι n y₀ mask words r⟩ :
          SeedPlacementCode)) := by
  simp only [r5ValidProgram, r5Program, r5SeedList, List.map_cons]

/-- Every emitted tile is a platform tile, from the key-level stock hypotheses. -/
theorem fullM_tiles
    (hstockC : ∀ t ∈ centreTiles mask, mapTile (ι ∘ sideLabel 0) t ∈ platform.tileSet)
    (hstockS : ∀ k, mask k = true → ∀ t, SideKey t →
      mapTile (ι ∘ sideLabel k) (rotateTile (qt k) t) ∈ platform.tileSet) :
    ∀ c ∈ fullM ι n y₀ mask words, c.tile ∈ platform.tileSet := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
    change mapTile _ (rotateTile .zero c0.tile) ∈ _
    rw [rotateTile_zero]
    apply hstockC
    rcases List.mem_cons.mp hc0 with rfl | hc0
    · simp [centreTiles]
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hc0
      unfold trunkT
      split <;> simp [centreTiles]
  · obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp hc
    by_cases hm : mask k = true
    · rw [if_pos hm] at hk
      obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hk
      apply hstockS k hm
      rcases List.mem_append.mp hc0 with hc0 | hc0
      · left
        rcases List.mem_append.mp hc0 with hc0 | hc0
        · rcases List.mem_append.mp hc0 with hc0 | hc0
          · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hc0
            simp only [northCell, northT]; split <;> simp [laneTiles]
          · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hc0
            simp only [westCell, westT]; split <;> simp [laneTiles]
        · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hc0
          simp [riserCell, laneTiles]
      · right
        obtain ⟨i, -, e, he, rfl⟩ := mem_seedManifest.mp hc0
        exact Tile.Construction.Seed.Columns.tile_mem_tileSet he
    · rw [if_neg hm] at hk; simp at hk

variable (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n)
  (hstockC : ∀ t ∈ centreTiles mask, mapTile (ι ∘ sideLabel 0) t ∈ platform.tileSet)
  (hstockS : ∀ k, mask k = true → ∀ t, SideKey t →
    mapTile (ι ∘ sideLabel k) (rotateTile (qt k) t) ∈ platform.tileSet)

include hlen hstockC hstockS

theorem raw_fullM_placed {r : Position 3} (hr : r ∈ centreRel :: seedRelM n words mask) :
    ∃ t, (fullM ι n y₀ mask words).raw (placeR5 n y₀ r) = some t ∧ t ∈ platform.tileSet := by
  have hp : placeR5 n y₀ r ∈ (fullM ι n y₀ mask words).map SeedCell.position := by
    rw [fullM_pos]; exact List.mem_map_of_mem hr
  obtain ⟨c, hc, hcp⟩ := List.mem_map.mp hp
  refine ⟨c.tile, ?_, fullM_tiles hstockC hstockS c hc⟩
  rw [← hcp]
  exact Manifest.raw_apply_of_mem_of_position_nodup hc (fullM_nodup hlen)

/-- **The decoded program seed is the emitted manifest.** -/
theorem decodeSeed_eq_raw (scalePred : ℕ) (decoder : List (Option ℕ)) :
    (r5ValidProgram scalePred decoder index ι n y₀ mask words).decodeSeed index =
      (fullM ι n y₀ mask words).raw := by
  set prog := r5ValidProgram scalePred decoder index ι n y₀ mask words
  have hseed := r5ValidProgram_seed (index := index) (ι := ι) (n := n) (y₀ := y₀)
    (mask := mask) (words := words) scalePred decoder
  have hpos : prog.seed.map (fun e => e.position 3) =
      (centreRel :: seedRelM n words mask).map (placeR5 n y₀) := by
    rw [hseed, List.map_map]
    exact List.map_congr_left (fun r _ => position_posCode _ _)
  have hnd : (prog.seed.map fun e => e.position 3).Nodup := by
    rw [hpos]; exact (rel_nodup n words mask hlen).map (placeR5_injective n y₀)
  funext p
  by_cases hp : p ∈ (fullM ι n y₀ mask words).map SeedCell.position
  · rw [fullM_pos] at hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    obtain ⟨t, ht, htm⟩ := raw_fullM_placed hlen hstockC hstockS (y₀ := y₀) hr
    have hmem : (⟨posCode (placeR5 n y₀ r), r5Tid index ι n y₀ mask words r⟩ :
        SeedPlacementCode) ∈ prog.seed := by
      rw [hseed]; exact List.mem_map_of_mem hr
    have h := ProgramData.decodeSeed_eq_of_mem_of_nodup (index := index) hmem hnd
    rw [position_posCode] at h
    rw [h, ht]
    congr 1
    have hid : r5Tid index ι n y₀ mask words r = (index.idOf t htm : ℕ) := by
      unfold r5Tid; rw [ht, tidOf_some index htm]
    rw [hid, index.decodeTileId_of_lt (index.idOf t htm).isLt]
    simp
  · rw [Manifest.raw_apply_none_of_not_mem_position _ _ hp]
    cases hdec : prog.decodeSeed index p with
    | none => rfl
    | some τ =>
        exfalso
        obtain ⟨entry, hmem, hep, -⟩ := ProgramData.decodeSeed_eq_some hdec
        apply hp
        rw [fullM_pos, ← hpos, ← hep]
        exact List.mem_map_of_mem hmem

/-- **P13 `SeedValid`: the R5 macroseed program is a valid temperature-one seed**, for every
target size `n`, every placement `y₀`, every branch mask and every family of words of the R5
length `L = wordLengthR5 n`.

Hypotheses: `hstockC`/`hstockS` say that the finitely many seed key tiles (`SEEDC`, trunk,
the hub for this mask; the five lane tiles and the residue-template tiles, turned and
relabelled for each active side) are platform tiles under the label map `ι`; `hglue` says
that every glue in the image of `ι` is positive.  No other premise. -/
theorem r5Seed_valid (scalePred : ℕ) (decoder : List (Option ℕ))
    (hglue : ∀ a, 0 < platform.glue.strength (ι a)) :
    (r5ValidProgram scalePred decoder index ι n y₀ mask words).SeedValid index 1 := by
  set prog := r5ValidProgram scalePred decoder index ι n y₀ mask words
  have hseed := r5ValidProgram_seed (index := index) (ι := ι) (n := n) (y₀ := y₀)
    (mask := mask) (words := words) scalePred decoder
  have hdec := decodeSeed_eq_raw (index := index) (y₀ := y₀) hlen hstockC hstockS scalePred
    decoder
  have hconn := fullM_bindingConnected (G := platform.glue) (y₀ := y₀) (mask := mask) hlen hglue
  refine
    { coords_length := ?_
      tileId_lt := ?_
      positions_nodup := ?_
      isAssembly := ?_
      stable := ?_ }
  · intro entry hmem
    rw [hseed] at hmem
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hmem
    rfl
  · intro entry hmem
    rw [hseed] at hmem
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hmem
    obtain ⟨t, ht, htm⟩ := raw_fullM_placed hlen hstockC hstockS (y₀ := y₀) hr
    show r5Tid index ι n y₀ mask words r < index.tileCount
    unfold r5Tid
    rw [ht, tidOf_some index htm]
    exact (index.idOf t htm).isLt
  · rw [hseed, List.map_map]
    rw [show ((fun e : SeedPlacementCode => e.position 3) ∘ fun r =>
        (⟨posCode (placeR5 n y₀ r), r5Tid index ι n y₀ mask words r⟩ : SeedPlacementCode)) =
        placeR5 n y₀ from funext fun r => position_posCode _ _]
    exact (rel_nodup n words mask hlen).map (placeR5_injective n y₀)
  · rw [hdec]
    exact ⟨⟨_, rootW_mem (ι := ι) (words := words) (mask := mask) (y₀ := y₀) hlen⟩,
      bindingConnected_gridConnected hconn⟩
  · rw [hdec]
    exact stable_one_of_bindingConnected hconn

end Program

end Tile.Construction.Seed.MacroSeedValid



end

-- source: Tile.Construction.Seed.CodeBuilderSeed
section

set_option autoImplicit false

namespace Tile.Construction.Seed.CodeBuilderSeed

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Seed.MacroSeedValid

open Tile.Construction.Seed.MacroSeedGlue (mapTile)

variable {L : Type} [DecidableEq L] {platform : TilePlatform 3 L}

/-- Reuse the native seed certificate; no new seed stability proof is needed. -/
theorem codeSeedProgram_valid_proof (code : CanonicalTargetCode 2)
    (index : PlatformTileIndex platform) (ι : ℕ × Fin 4 → L)
    (scalePred : ℕ) (decoder : List (Option ℕ)) (y₀ : Position 2)
    (mask : Fin 4 → Bool) (words : Fin 4 → List Bool)
    (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 code.tiles.length)
    (hstockC : ∀ t ∈ centreTiles mask,
      mapTile (ι ∘ sideLabel 0) t ∈ platform.tileSet)
    (hstockS : ∀ k, mask k = true → ∀ t, SideKey t →
      mapTile (ι ∘ sideLabel k) (rotateTile (qt k) t) ∈ platform.tileSet)
    (hglue : ∀ a, 0 < platform.glue.strength (ι a)) :
    (codeSeedProgram code index ι scalePred decoder y₀ mask words).SeedValid index 1 := by
  exact r5Seed_valid (platform := platform) (index := index) (ι := ι)
    (n := code.tiles.length) (y₀ := y₀) (mask := mask) (words := words)
    hlen hstockC hstockS scalePred decoder hglue

end Tile.Construction.Seed.CodeBuilderSeed



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Seed in
open Tile.Construction.Seed.CodeBuilderSeed in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Construction.Seed.MacroSeedValid in
open Tile.Construction.Seed.MacroSeedGlue (mapTile) in
theorem solution :
    ∀ {L : Type} [DecidableEq L] {platform : TilePlatform 3 L} (code : CanonicalTargetCode 2)
    (index : PlatformTileIndex platform) (ι : ℕ × Fin 4 → L)
    (scalePred : ℕ) (decoder : List (Option ℕ)) (y₀ : Position 2)
    (mask : Fin 4 → Bool) (words : Fin 4 → List Bool)
    (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 code.tiles.length)
    (hstockC : ∀ t ∈ centreTiles mask,
      mapTile (ι ∘ sideLabel 0) t ∈ platform.tileSet)
    (hstockS : ∀ k, mask k = true → ∀ t, SideKey t →
      mapTile (ι ∘ sideLabel k) (rotateTile (qt k) t) ∈ platform.tileSet)
    (hglue : ∀ a, 0 < platform.glue.strength (ι a)),
    (codeSeedProgram code index ι scalePred decoder y₀ mask words).SeedValid index 1 :=
  @Tile.Construction.Seed.CodeBuilderSeed.codeSeedProgram_valid_proof
end
