-- Prove2me | solution 1 for Tile.Construction.Seed.CodeBuilderSeedFields.seedFields_of_emitted
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-23T03:39:58.989804+00:00
-- url     : https://prove2.me/submissions/bcb524f4-69cb-4ed8-9a00-19242dd62765

import Definitions.hex_32.hex_e6.Def_Tile_Blocks_StatewiseClean
import Definitions.hex_64.hex_fa.Def_Tile_Simulation_AnchorDecoded
import Definitions.hex_37.hex_14.Def_Tile_Construction_Seed_ClosureZLabels_grp
import Definitions.hex_0f.hex_5f.Def_Tile_Construction_Chain_RetentionSeedLayout
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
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
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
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
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.List.Zip
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Lemmas
import Init.Data.Option.Basic
import Init.Data.Ord.Basic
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
import Init.WF
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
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
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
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
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.SProd
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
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
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum.Result
import Init.Data.List.BasicAux
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Log2
import Init.Data.Rat.Basic
import Init.Util
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Order.CauSeq.Basic
import Mathlib.Algebra.Order.CauSeq.Completion
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Algebra.Ring.Rat
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Int
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.PNat.Notation
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rel
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.Operations
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.Filter.Defs
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.Notation
import Mathlib.Order.OrderDual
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
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.Multiset.Basic
import Mathlib.Logic.ExistsUnique

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Blocks.Clean
section

namespace Tile

namespace Blocks

namespace WithinOneFace

theorem translate {d : ℕ} (v : Geometry.Position d)
    {p q : Geometry.Position d} (h : WithinOneFace p q) :
    WithinOneFace (Geometry.Position.translate v p)
      (Geometry.Position.translate v q) := by
  rcases h with rfl | hadj
  · exact refl _
  · exact Or.inr (hadj.translate v)

end WithinOneFace

end Blocks

end Tile



end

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

theorem checks_hi (b f l : Bool) : ∀ e ∈ T b f l, e.x ≤ 32 := by
  have h := checks_template hT b f l
  simp only [templateB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.2

theorem checks_lo (b l : Bool) : ∀ e ∈ T b false l, -1 ≤ e.x := by
  have h := checks_template hT b false l
  simp only [templateB, Bool.and_eq_true, Bool.false_or, List.all_eq_true,
    decide_eq_true_eq] at h
  exact h.1.1.2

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

end Separation

section Reach

variable {T : Templates} (hT : checksB T = true) (o : Position 3) (w : List Bool)

include hT

end Reach

section Exposed

variable {T : Templates} (hT : checksB T = true) (o : Position 3) (w : List Bool)

include hT

variable {code : ℕ} (hE : exposedB T code = true)

include hE

end Exposed

end Tile.Construction.Seed.Columns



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

/-- `List.find?` returns the first match, so an element is found as soon as no
earlier element matches.  This is the weaker hypothesis `decodeSeed` actually
needs: full `Nodup` is sufficient but not necessary. -/
theorem find?_eq_of_no_earlier {α β : Type*} [DecidableEq β]
    (f : α → β) : ∀ (pre : List α) (a : α) (post : List α),
      (∀ e ∈ pre, f e ≠ f a) →
      (pre ++ a :: post).find? (fun e => decide (f e = f a)) = some a := by
  intro pre
  induction pre with
  | nil => intro a post _; simp [List.find?_cons_of_pos]
  | cons head tail ih =>
      intro a post hpre
      have hhead : f head ≠ f a := hpre head (by simp)
      rw [List.cons_append, List.find?_cons_of_neg (by simpa using hhead)]
      exact ih a post (fun e hmem => hpre e (by simp [hmem]))

/-- A listed placement is honoured whenever no earlier placement claims its
cell.  This is the form the seed manifest can discharge cheaply: the certified
root component lives in a different macroblock, so `blockIndex` separates it
from every manifest cell without any global `Nodup`. -/
theorem decodeSeed_eq_of_no_earlier {program : ProgramData}
    {index : PlatformTileIndex platform} {entry : SeedPlacementCode}
    {pre post : List SeedPlacementCode}
    (hsplit : program.seed = pre ++ entry :: post)
    (hpre : ∀ e ∈ pre, e.position (d := d) ≠ entry.position d) :
    program.decodeSeed index (entry.position d) =
      some (index.decodeTileId entry.tileId) := by
  simp only [decodeSeed, hsplit]
  rw [find?_eq_of_no_earlier (fun e => e.position (d := d)) pre entry post hpre]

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

theorem ediv_block (c H b x : ℤ) (hc : c = 2 * H) (h0 : -H ≤ x) (h1 : x < H) :
    (c * b + H + x) / c = b := by
  have hpos : 0 < c := by omega
  rw [show c * b + H + x = (H + x) + b * c by ring,
    Int.add_mul_ediv_right _ _ (ne_of_gt hpos),
    Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]

theorem scaleInt_eq (n : ℕ) :
    scaleInt (Tile.Construction.Model.Repr.blockScale n) =
        (Tile.Construction.Model.Scale.scaleR5 n : ℤ) := rfl

/-- A centred offset in the cube stays in its block. -/
theorem blockIndex_at (n : ℕ) (q : Position 3) {w : Pt}
    (h : InCube (Tile.Construction.Model.Repr.halfScale n) w) :
    blockIndex (Tile.Construction.Model.Repr.blockScale n) (at_ n q w) = q := by
  have hc := scale_eq_two_half n
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  funext k
  change (scaleInt (Tile.Construction.Model.Repr.blockScale n) * q k +
      Tile.Construction.Model.Repr.halfScale n + vec w k) /
    scaleInt (Tile.Construction.Model.Repr.blockScale n) = q k
  rw [scaleInt_eq]
  fin_cases k
  · exact ediv_block _ _ _ _ hc h1 h2
  · exact ediv_block _ _ _ _ hc h3 h4
  · exact ediv_block _ _ _ _ hc h5 h6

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

/-- **Every listed box sits in its block and meets only the strip facing the seed
block**, for every `n`. -/
theorem seedBox_ok (n : ℕ) {B : SeedBox} (hB : B ∈ seedBoxes n) {r : Pt} (hr : InBox B r) :
    InCube (Tile.Construction.Model.Repr.halfScale n) (local_ n B.K r) ∧
      ∀ f : Fin 4, InStrip (Tile.Construction.Model.Repr.halfScale n) f (local_ n B.K r) → dirOf f =
          B.K := by
  have hw := half_ge_width n
  have hc := scale_eq_two_half n
  have hL : (0 : ℤ) ≤ Lz n := by unfold Lz; positivity
  obtain ⟨x, y, z⟩ := r
  simp only [seedBoxes, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [InBox] at hr <;>
    exact ⟨by simp only [InCube, local_, hc]; omega, fun f hf => by
      simp only [local_, hc] at hf
      fin_cases f <;> simp only [InStrip, dirOf] at hf ⊢ <;> first | rfl | omega⟩

/-- Moving the signed offset to block `K`: `at_ n q r = at_ n (q + K) (r - c·K)`. -/
theorem at_local (n : ℕ) (q : Position 3) (K r : Pt) :
    at_ n q r = at_ n (q + vec K) (local_ n K r) := by
  funext k
  simp only [at_, scaleInt_eq, local_, Pi.add_apply]
  fin_cases k <;> simp [vec] <;> ring

/-- `at_ n q r` is the the source analysis placement `origin(c, q) + (c/2, c/2, c/2) + r`
(`Tile.Construction.Seed.MacroSeedDecode.placeR5` with `q = slice.embed p₀`). -/
theorem at_eq_origin_add (n : ℕ) (q : Position 3) (r : Pt) :
    at_ n q r = Position.translate (Blocks.origin (Tile.Construction.Model.Repr.blockScale n) q)
      (Position.translate (Tile.Construction.Model.Repr.frameShift n) (vec r)) := by
  funext k
  simp only [at_, Position.translate, Blocks.origin, Tile.Construction.Model.Repr.frameShift,
      Pi.add_apply]
  fin_cases k <;> simp [Tile.Construction.Race.Generated.pos, vec] <;> ring

variable {SL : Type} [DecidableEq SL]

end Tile.Construction.Chain.RetentionSeedLayout



end

-- source: Tile.Construction.Seed.MacroSeedDecode
section

set_option autoImplicit false

namespace Tile.Construction.Seed.MacroSeedDecode

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Model.Witness

/-- The decoded seed of a code with one seed entry `(p, i)` is the singleton
configuration `p.decode ↦ tileOfId i`. -/
theorem decodeSeed_singleton {d : ℕ} {code : CanonicalTargetCode d}
    {e : PositionCode × ℕ} (hseed : code.seed = [e]) (y : Position d) :
    code.decodeSeed y = if e.1.decode d = y then some (code.tileOfId e.2) else none := by
  simp only [CanonicalTargetCode.decodeSeed, hseed, List.find?_cons, List.find?_nil]
  by_cases h : e.1.decode d = y <;> simp [h]

variable {L : Type} [DecidableEq L] {platform : TilePlatform 3 L}
  {index : PlatformTileIndex platform} {code : CanonicalTargetCode 2} {hcode : code.Valid}

/-- The decoder of block `y` reads the macroseed's centre cell of `y`. -/
theorem layout_center_extract (D : R5CodeData platform index code hcode)
    (slice : SliceEmbedding 2 3) (y : Position 2) :
    extract D.scale D.simulator.seed (slice.embed y) D.layout.center =
      D.simulator.seed (centreCell D slice y) := rfl

/-- A block whose centre is vacant decodes to nothing (the decoder reads the centre
first). -/
theorem represented_eq_none_of_vacant (D : R5CodeData platform index code hcode)
    (slice : SliceEmbedding 2 3) (y : Position 2)
    (hvac : D.simulator.seed (centreCell D slice y) = none) :
    D.representation.represented slice D.simulator.seed y = none := by
  rw [Representation.represented_apply]
  change D.layout.decode (extract D.scale D.simulator.seed (slice.embed y)) = none
  cases hdec : D.layout.decode (extract D.scale D.simulator.seed (slice.embed y)) with
  | none => rfl
  | some t =>
      obtain ⟨τ, hc, _⟩ := (D.layout.decode_eq_some_iff _ t).mp hdec
      rw [layout_center_extract, hvac] at hc
      exact absurd hc (by simp)

/-- The seed block decodes to `t₀` through the seed branch (`decode_seed`). -/
theorem represented_seed_block {D : R5CodeData platform index code hcode}
    {slice : SliceEmbedding 2 3} {y₀ : Position 2} {τ₀ : TileType 3 (GluePort L)}
    {t₀ : TileType 2 (GluePort code.Label)}
    (hc : D.simulator.seed (centreCell D slice y₀) = some τ₀) (hs : D.seedOf τ₀ = some t₀) :
    D.representation.represented slice D.simulator.seed y₀ = some t₀ := by
  rw [Representation.represented_apply]
  exact D.layout.decode_seed (c := extract D.scale D.simulator.seed (slice.embed y₀))
    (by rw [layout_center_extract]; exact hc) hs

/-- **The represented image of the macroseed is the singleton `y₀ ↦ t₀`.** -/
theorem represented_seed_eq {D : R5CodeData platform index code hcode}
    {slice : SliceEmbedding 2 3} {y₀ : Position 2} {t₀ : TileType 2 (GluePort code.Label)}
    (hcen : SeedCentreCensus D slice y₀ t₀) (y : Position 2) :
    D.representation.represented slice D.simulator.seed y =
      if y₀ = y then some t₀ else none := by
  by_cases hy : y₀ = y
  · subst hy
    obtain ⟨τ₀, hc, hs⟩ := hcen.centre
    rw [if_pos rfl]
    exact represented_seed_block hc hs
  · rw [if_neg hy]
    exact represented_eq_none_of_vacant D slice y (hcen.vacant y (Ne.symm hy))

/-- **A2 (`R5Residuals.seed_decodes`) from the census.**  For a singleton target seed
`code.seed = [e]` whose position is the seed block and whose tile is the `SEEDC`'s seed
table entry, the macroseed represents exactly the code's target seed. -/
theorem seed_decodes_of_census {D : R5CodeData platform index code hcode}
    {slice : SliceEmbedding 2 3} {e : PositionCode × ℕ} (hseed : code.seed = [e])
    (hcen : SeedCentreCensus D slice (e.1.decode 2) (code.tileOfId e.2)) :
    D.representation.represented slice D.simulator.seed = (code.system hcode).seed := by
  funext y
  rw [represented_seed_eq hcen y]
  exact (decodeSeed_singleton hseed y).symm

/-- **A3 (`R5Residuals.seed_quiescent`, exactly `AnchorDecoded`) from the census**: the
only occupied centre is the seed block's, and it decodes. -/
theorem seed_quiescent_of_census {D : R5CodeData platform index code hcode}
    {slice : SliceEmbedding 2 3} {y₀ : Position 2} {t₀ : TileType 2 (GluePort code.Label)}
    (hcen : SeedCentreCensus D slice y₀ t₀) :
    D.representation.AnchorDecoded slice D.anchor D.simulator.seed := by
  intro y hy
  by_cases h : y = y₀
  · subst h
    rw [represented_seed_eq hcen y, if_pos rfl]
    exact Option.some_ne_none t₀
  · exact absurd (hcen.vacant y h) hy

/-- **A4 at the seed (`R5Residuals.blockNearRepresented_seed`)** from the census and the
support: every macroseed tile lies in a block within one macro-face of the seed block,
which is represented. -/
theorem blockNearRepresented_seed_of_support {D : R5CodeData platform index code hcode}
    {slice : SliceEmbedding 2 3} {y₀ : Position 2} {t₀ : TileType 2 (GluePort code.Label)}
    (hcen : SeedCentreCensus D slice y₀ t₀) (hsupp : SeedSupport D slice y₀) :
    System.StatewiseHolds D.simulator
      (Tile.Blocks.DynamicalObligations.BlockNearRepresented D.representation slice D.simulator)
      D.simulator.seedState := by
  intro q tile hq b hb
  rw [mem_cells_iff] at hb
  subst hb
  refine ⟨y₀, ?_, hsupp q (by
    rw [show D.simulator.seed q = D.simulator.seedState.1 q from rfl, hq]
    exact Option.some_ne_none tile)⟩
  change D.representation.represented slice D.simulator.seedState.1 y₀ ≠ none
  change D.representation.represented slice D.simulator.seed y₀ ≠ none
  rw [represented_seed_eq hcen y₀, if_pos rfl]
  exact Option.some_ne_none t₀

/-- **The three P13 decode fields of `R5Residuals` at once** (A2, A3, A4-seed), on the
grid slice, from the census and the support. -/
theorem seedFields_of_census {D : R5CodeData platform index code hcode}
    {e : PositionCode × ℕ} (hseed : code.seed = [e])
    (hcen : SeedCentreCensus D Tile.Construction.Encoding.GridLayout.slice (e.1.decode 2)
        (code.tileOfId e.2))
    (hsupp : SeedSupport D Tile.Construction.Encoding.GridLayout.slice (e.1.decode 2)) :
    D.representation.represented Tile.Construction.Encoding.GridLayout.slice D.simulator.seed =
        (code.system hcode).seed ∧
      D.representation.AnchorDecoded Tile.Construction.Encoding.GridLayout.slice D.anchor
          D.simulator.seed ∧
      System.StatewiseHolds D.simulator
        (Tile.Blocks.DynamicalObligations.BlockNearRepresented D.representation
            Tile.Construction.Encoding.GridLayout.slice
          D.simulator)
        D.simulator.seedState :=
  ⟨seed_decodes_of_census hseed hcen, seed_quiescent_of_census hcen,
    blockNearRepresented_seed_of_support hcen hsupp⟩

/-- A signed cell whose shifted coordinates lie in `[0, c(n))` is placed at the cell of
the seed block with offset `blockOff n r`. -/
theorem placeR5_eq_cellOf (n : ℕ) (p₀ : Position 2) (r : Position 3)
    (hin : ∀ i, 0 ≤ Position.translate (Tile.Construction.Model.Repr.frameShift n) r i ∧
      Position.translate (Tile.Construction.Model.Repr.frameShift n) r i <
          scaleInt (Tile.Construction.Model.Repr.blockScale n)) :
    placeR5 n p₀ r =
      cellOf (Tile.Construction.Model.Repr.blockScale n)
          (Tile.Construction.Encoding.GridLayout.slice.embed p₀)
          (Tile.Construction.Model.Repr.blockOff n r) := by
  funext i
  simp only [placeR5, cellOf, Blocks.origin, Position.translate_apply,
      Tile.Construction.Model.Repr.blockOff]
  rw [offset_coe, offsetInt_apply]
  exact congrArg _ (Int.emod_eq_of_lt (hin i).1 (hin i).2).symm

/-- **The race centre is placed at the decoder's centre cell, for every `n`**:
`Φ(n, p₀, (0,0,-14)) = cellOf (embed p₀) (centerOff n)`. -/
theorem placeR5_centre (n : ℕ) (p₀ : Position 2) :
    placeR5 n p₀ (Tile.Construction.Race.Generated.cellPos Tile.Construction.Race.Race.centreCell) =
      cellOf (Tile.Construction.Model.Repr.blockScale n)
          (Tile.Construction.Encoding.GridLayout.slice.embed p₀)
          (Tile.Construction.Model.Repr.centerOff n) :=
  placeR5_eq_cellOf n p₀ _ (Tile.Construction.Model.Repr.centerOff_shift_inBounds n)

end Tile.Construction.Seed.MacroSeedDecode



end

-- source: Tile.Construction.Seed.MacroSeedCensus
section

set_option autoImplicit false

namespace Tile.Construction.Seed.MacroSeedCensus

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Model.Witness Tile.Construction.Seed.MacroSeedDecode

theorem rho_z (k : Fin 4) (p : Position 3) : rho k p 2 = p 2 := by
  fin_cases k <;> rfl

/-- The riser column is strictly inside one block side: `0 < 32L + 58 < c`. -/
theorem laneX_bounds (n : ℕ) : 0 < -laneX n ∧ -laneX n <
    Tile.Construction.Model.Scale.scaleR5 n := by
  have h := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.2.1
  unfold laneX
  omega

/-- An integer strictly between `0` and `c` in absolute value is not a multiple of `c`. -/
theorem ne_mul_of_bounds {c v d : ℤ} (hv : 0 < v) (hvc : v < c) : v ≠ c * d ∧ -v ≠ c * d := by
  constructor
  · intro h
    rcases lt_trichotomy d 0 with hd | hd | hd
    · nlinarith
    · subst hd; omega
    · nlinarith
  · intro h
    rcases lt_trichotomy d 0 with hd | hd | hd
    · nlinarith
    · subst hd; omega
    · nlinarith

/-- The residue cells of a template family avoiding `z = -14`, on an origin in the plane
`z = 0`, avoid `z = -14`. -/
theorem residue_z_ne {T : Tile.Construction.Seed.Columns.Templates}
    (hT : ∀ b f l, ∀ e ∈ T b f l, e.z ≠ -14) {o : Position 3} (ho : o 2 = 0)
    {w : List Bool} {p : Position 3}
    (hp : p ∈ (Tile.Construction.Seed.Columns.seedManifest T o w).map (·.position)) : p 2 ≠
        -14 := by
  obtain ⟨cell, hc, rfl⟩ := List.mem_map.mp hp
  obtain ⟨i, -, e, he, rfl⟩ := Tile.Construction.Seed.Columns.mem_seedManifest.mp hc
  have hez := hT _ _ _ e he
  change (o + Tile.Construction.Seed.Columns.pos _ e.y e.z) 2 ≠ -14
  simp [Tile.Construction.Seed.Columns.pos, ho, hez]

/-- A lane cell at `z = -14` is the riser cell `(Xb, Yb, -14)`. -/
theorem lanePath_z (n : ℕ) {p : Position 3} (hp : p ∈ lanePath n) (hz : p 2 = -14) :
    p = pos (laneX n) (laneY n) (-14) := by
  unfold lanePath at hp
  rcases List.mem_append.mp hp with hp | hp
  · rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hp
      simp [pos] at hz
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hp
      simp [pos] at hz
  · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hp
    have hj : (j : ℤ) = 17 := by simp [pos] at hz; omega
    rw [hj]
    norm_num

/-- **No non-`SEEDC` cell of the emitted macroseed is at a slice-block centre**, for every
`n`, every word family and every residue origin in the plane `z = 0`. -/
theorem seedRel_centre_free (n : ℕ) {T : Tile.Construction.Seed.Columns.Templates}
    (hT : ∀ b f l, ∀ e ∈ T b f l, e.z ≠ -14) {o : Fin 4 → Position 3} (ho : ∀ k, o k 2 = 0)
    (words : Fin 4 → List Bool) {r : Position 3} (hr : r ∈ seedRel n T o words)
    (dx dy : ℤ) : r ≠ pos ((Tile.Construction.Model.Scale.scaleR5 n : ℤ) * dx)
        ((Tile.Construction.Model.Scale.scaleR5 n : ℤ) * dy) (-14) := by
  intro hre
  have hz : r 2 = -14 := by rw [hre]; rfl
  unfold seedRel at hr
  rcases List.mem_append.mp hr with ht | hr
  · unfold trunk at ht
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp ht
    simp [pos] at hz
    omega
  · obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp hr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hk
    rw [rho_z] at hz
    rcases List.mem_append.mp hq with hq | hq
    · have hqe := lanePath_z n hq hz
      subst hqe
      obtain ⟨h1, h2⟩ := laneX_bounds n
      have hne := ne_mul_of_bounds h1 h2 (d := dx)
      have hne' := ne_mul_of_bounds h1 h2 (d := dy)
      have h0 := congrFun hre 0
      have h1' := congrFun hre 1
      fin_cases k <;> simp [rho, pos] at h0 h1' <;> first
        | exact hne.2 (by linarith) | exact hne'.2 (by linarith)
        | exact hne.1 (by linarith) | exact hne'.1 (by linarith)
    · exact residue_z_ne hT (ho k) hq hz

/-- The macroseed placement differs between two target blocks by `c` times their
difference, laterally, and not at all vertically. -/
theorem placeR5_apply (n : ℕ) (p : Position 2) (r : Position 3) (i : Fin 3) :
    placeR5 n p r i =
      scaleInt (Tile.Construction.Model.Repr.blockScale n) *
          Tile.Construction.Encoding.GridLayout.slice.embed p i +
        Tile.Construction.Model.Repr.frameShift n i + r i := by
  simp [placeR5, Position.translate_apply, Blocks.origin, add_assoc]

/-- If a placed cell of block `y₀` is the placed race centre of block `y`, its signed
coordinates are `(c·(y-y₀), -14)`. -/
theorem rel_of_placeR5_eq (n : ℕ) {y₀ y : Position 2} {r : Position 3}
    (h : placeR5 n y₀ r = placeR5 n y (Tile.Construction.Race.Generated.cellPos
        Tile.Construction.Race.Race.centreCell)) :
    r = pos ((Tile.Construction.Model.Scale.scaleR5 n : ℤ) * (y 0 - y₀ 0))
        ((Tile.Construction.Model.Scale.scaleR5 n : ℤ) * (y 1 - y₀ 1)) (-14) := by
  have hs : scaleInt (Tile.Construction.Model.Repr.blockScale n) =
      (Tile.Construction.Model.Scale.scaleR5 n : ℤ) := rfl
  funext i
  have hi := congrFun h i
  rw [placeR5_apply, placeR5_apply, hs] at hi
  fin_cases i <;>
    simp [Tile.Construction.Encoding.GridLayout.slice, SliceEmbedding.plane2In3_embed,
        Tile.Construction.Race.Generated.cellPos,
      Tile.Construction.Race.Generated.pos, Tile.Construction.Race.Race.centreCell,
          pos] at hi ⊢ <;> linarith

/-- Two target blocks with the same placed race centre are equal. -/
theorem eq_of_placeR5_centre_eq (n : ℕ) {y₀ y : Position 2}
    (h : placeR5 n y₀ (Tile.Construction.Race.Generated.cellPos
        Tile.Construction.Race.Race.centreCell) =
      placeR5 n y (Tile.Construction.Race.Generated.cellPos
          Tile.Construction.Race.Race.centreCell)) : y₀ = y := by
  have hr := rel_of_placeR5_eq n h
  have hc : (0 : ℤ) < Tile.Construction.Model.Scale.scaleR5 n := by
    have := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.1; omega
  have h0 := congrFun hr 0
  have h1 := congrFun hr 1
  simp [Tile.Construction.Race.Generated.cellPos, Tile.Construction.Race.Generated.pos,
      Tile.Construction.Race.Race.centreCell,
    pos] at h0 h1
  funext i
  fin_cases i
  · rcases h0 with h0 | h0
    · omega
    · simp; omega
  · rcases h1 with h1 | h1
    · omega
    · simp; omega

variable {L : Type} [DecidableEq L] {platform : TilePlatform 3 L}
  {index : PlatformTileIndex platform} {code : CanonicalTargetCode 2} {hcode : code.Valid}

/-- The decoder's centre cell of `D` is the placed race centre, when `D` has R5's scale
and centre (`D.scale_eq` and the centre agreeing with `centerOff D.n` coordinatewise). -/
theorem centreCell_eq_placeR5 (D : R5CodeData platform index code hcode)
    (hcenter : ∀ i, ((D.center i : Fin D.scale) : ℕ) =
        ((Tile.Construction.Model.Repr.centerOff D.n i : Fin _) : ℕ))
    (y : Position 2) :
    centreCell D Tile.Construction.Encoding.GridLayout.slice y =
      placeR5 D.n y (Tile.Construction.Race.Generated.cellPos
          Tile.Construction.Race.Race.centreCell) := by
  rw [placeR5_centre]
  funext i
  simp only [centreCell, cellOf]
  rw [hcenter i, D.scale_eq]

/-- **The centre census of the emitted macroseed**, for every `n`: if the program's seed
list is the `SEEDC` placement at the placed race centre of `y₀` followed by placements
of `seedRel` cells (all through `placeR5 D.n y₀`), and the seed table names the `SEEDC`
tile `t₀`, then `SeedCentreCensus` holds. -/
theorem census_emitted (D : R5CodeData platform index code hcode)
    (hcenter : ∀ i, ((D.center i : Fin D.scale) : ℕ) =
        ((Tile.Construction.Model.Repr.centerOff D.n i : Fin _) : ℕ))
    {T : Tile.Construction.Seed.Columns.Templates} (hT : ∀ b f l, ∀ e ∈ T b f l, e.z ≠ -14)
    {o : Fin 4 → Position 3} (ho : ∀ k, o k 2 = 0) (words : Fin 4 → List Bool)
    {y₀ : Position 2} {t₀ : TileType 2 (GluePort code.Label)}
    {seedc : SeedPlacementCode} {rest : List SeedPlacementCode}
    (hprog : D.program.seed = seedc :: rest)
    (hseedc : seedc.position 3 =
      placeR5 D.n y₀ (Tile.Construction.Race.Generated.cellPos
          Tile.Construction.Race.Race.centreCell))
    (hrest : ∀ e ∈ rest, ∃ r ∈ seedRel D.n T o words, e.position 3 = placeR5 D.n y₀ r)
    (htable : D.seedOf (index.decodeTileId seedc.tileId) = some t₀) :
    SeedCentreCensus D Tile.Construction.Encoding.GridLayout.slice y₀ t₀ := by
  have hsim : D.simulator.seed = D.program.decodeSeed index := rfl
  constructor
  · refine ⟨index.decodeTileId seedc.tileId, ?_, htable⟩
    rw [hsim, centreCell_eq_placeR5 D hcenter, ← hseedc]
    exact ProgramData.decodeSeed_eq_of_no_earlier (pre := []) (post := rest) (by simpa using hprog)
      (by simp)
  · intro y hy
    rw [hsim]
    cases hdec : D.program.decodeSeed index (centreCell D
        Tile.Construction.Encoding.GridLayout.slice y) with
    | none => rfl
    | some τ =>
        exfalso
        obtain ⟨entry, hmem, hpos, -⟩ := ProgramData.decodeSeed_eq_some hdec
        rw [centreCell_eq_placeR5 D hcenter] at hpos
        rw [hprog, List.mem_cons] at hmem
        rcases hmem with rfl | hmem
        · rw [hseedc] at hpos
          exact hy (eq_of_placeR5_centre_eq D.n hpos).symm
        · obtain ⟨r, hr, hre⟩ := hrest entry hmem
          rw [hre] at hpos
          exact seedRel_centre_free D.n hT ho words hr _ _ (rel_of_placeR5_eq D.n hpos)

end Tile.Construction.Seed.MacroSeedCensus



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

open Tile.Construction.Chain.RetentionSeedLayout (SeedLayout seedBoxes InBox)

open Tile.Construction.Chain.RetentionCommit (InCube at_ dirOf)

open Tile.Construction.Chain.RetentionHome (Lz vec)

open Tile.Construction.Model.ServiceInstallLayout (rotSide)

open Tile.Construction.Model.Scale (Pt)

theorem resOK_all : ∀ b f l : Bool, (branchTemplates b f l).all (resOK b f l) = true := by
  decide +kernel

/-- **The residue cells of every branch template**, at depth `e.y + 97 ≥ 113`. -/
theorem branch_resCell (b f l : Bool) (e : Entry) (he : e ∈ branchTemplates b f l)
    (hy : 16 ≤ e.y) :
    (e.x, e.y + 97, e.z) ∈ resCol b f ∨
      (l = true ∧ (e.x - 32, e.y + 97, e.z) ∈ resEnd) ∨
      (l = false ∧ ∀ b' : Bool, (e.x - 32, e.y + 97, e.z) ∈ resCol b' false) := by
  have h := List.all_eq_true.mp (resOK_all b f l) e he
  have hy' : ¬ e.y < 16 := by omega
  simp only [resOK, decide_eq_false hy', Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    List.contains_iff_mem, Bool.not_eq_true'] at h
  rcases h with (h | ⟨hl, h⟩) | ⟨⟨hl, h0⟩, h1⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨hl, h⟩)
  · refine Or.inr (Or.inr ⟨hl, fun b' => ?_⟩)
    cases b' <;> assumption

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

/-- The axis cells `(0, y, z)` with `0 ≤ y ≤ H`, `-32 ≤ z ≤ -14`. -/
theorem sideOK_axis (n : ℕ) (w : List Bool) {y z : ℤ} (hy0 : 0 ≤ y)
    (hy : y ≤ Tile.Construction.Model.Repr.halfScale n) (hz0 : -32 ≤ z) (hz : z ≤ -14) :
        SideOK n w 0 y z := by
  have hw := half_ge n
  have hL := Lz_nonneg n
  refine ⟨by omega, le_rfl, hy0, by omega, hz0, by omega, fun _ => ⟨rfl, hz⟩, fun h => ?_⟩
  left; omega

/-- The lane cells. -/
theorem sideOK_lane (n : ℕ) (w : List Bool) {q : Position 3} (hq : q ∈ lanePath n) :
    SideOK n w (q 0) (q 1) (q 2) := by
  have hw := half_ge n
  have hL := Lz_nonneg n
  have hY := laneY_eq n
  have hX := laneX_eq n
  unfold lanePath at hq
  rcases List.mem_append.mp hq with hq | hq
  · rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
      have hj' : (j : ℤ) < laneY n := by
        have := List.mem_range.mp hj; omega
      simp only [Tile.Construction.Seed.MacroSeedCensus.pos, Matrix.cons_val_zero,
          Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      refine ⟨by omega, le_rfl, by omega, by omega, le_rfl, by omega,
        fun _ => ⟨rfl, by omega⟩, fun _ => Or.inl (by omega)⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
      have hj' : (j : ℤ) < -laneX n := by
        have := List.mem_range.mp hj; omega
      simp only [Tile.Construction.Seed.MacroSeedCensus.pos, Matrix.cons_val_zero,
          Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      refine ⟨by omega, by omega, by omega, by omega, le_rfl, by omega,
        fun h => absurd h (by omega), fun _ => Or.inl (by omega)⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
    have hj' := List.mem_range.mp hj
    simp only [Tile.Construction.Seed.MacroSeedCensus.pos, Matrix.cons_val_zero,
        Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      fun h => absurd h (by omega), fun _ => Or.inl (by omega)⟩

/-- The residue cells. -/
theorem sideOK_residue (n : ℕ) {w : List Bool} (hlen : w.length =
    Tile.Construction.Model.Scale.wordLengthR5 n)
    {q : Position 3} (hq : q ∈ (seedManifest branchTemplates (resOrigin n) w).map (·.position)) :
    SideOK n w (q 0) (q 1) (q 2) := by
  have hw := half_ge n
  have hL := Lz_nonneg n
  have hLw : (w.length : ℤ) = Lz n := by rw [hlen]; rfl
  obtain ⟨cell, hc, rfl⟩ := List.mem_map.mp hq
  obtain ⟨i, hi, e, he, rfl⟩ := mem_seedManifest.mp hc
  have hb := branchTemplates_bounds _ _ _ e he
  have hi' : (i : ℤ) + 1 ≤ Lz n := by omega
  have hx : (Tile.Construction.Seed.Columns.colCell (resOrigin n) i e).position 0 =
      -(32 * Lz n + 17) + (32 * (i : ℤ) + e.x) := by
    simp [Tile.Construction.Seed.Columns.colCell, cellPos, resOrigin,
        Tile.Construction.Seed.Columns.pos, Tile.Construction.Seed.MacroSeedCensus.pos]
  have hy : (Tile.Construction.Seed.Columns.colCell (resOrigin n) i e).position 1 =
      Tile.Construction.Model.Repr.halfScale n + 97 + e.y := by
    simp [Tile.Construction.Seed.Columns.colCell, cellPos, resOrigin,
        Tile.Construction.Seed.Columns.pos, Tile.Construction.Seed.MacroSeedCensus.pos]
  have hz : (Tile.Construction.Seed.Columns.colCell (resOrigin n) i e).position 2 = e.z := by
    simp [Tile.Construction.Seed.Columns.colCell, cellPos, resOrigin,
        Tile.Construction.Seed.Columns.pos, Tile.Construction.Seed.MacroSeedCensus.pos]
  rw [hx, hy, hz]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
    fun h => absurd h (by omega), fun _ => ?_⟩
  by_cases hd : e.y < 16
  · left; omega
  right
  have hdep : Tile.Construction.Model.Repr.halfScale n + 97 + e.y -
      Tile.Construction.Model.Repr.halfScale n = e.y + 97 := by ring
  have hu : -(32 * Lz n + 17) + (32 * (i : ℤ) + e.x) + 32 * Lz n + 17 = 32 * (i : ℤ) + e.x := by
    ring
  rw [hdep, hu]
  have hget : w.getD i false = w[i] := by simp [List.getD_eq_getElem?_getD, hi]
  have he' : e ∈ branchTemplates w[i] (decide (i = 0)) (i + 1 == w.length) := by
    have : Tile.Construction.Seed.Columns.colTemplate branchTemplates w i =
        branchTemplates w[i] (decide (i = 0)) (i + 1 == w.length) := by
      unfold Tile.Construction.Seed.Columns.colTemplate
      rw [hget]
      congr 1
    rw [← this]; exact he
  rcases branch_resCell _ _ _ e he' (by omega) with h | ⟨hl, h⟩ | ⟨hl, h⟩
  · left
    refine ⟨i, hi, ?_⟩
    have : 32 * (i : ℤ) + e.x - 32 * (i : ℤ) = e.x := by ring
    rw [this]; exact h
  · right
    have hil : i + 1 = w.length := by simpa using hl
    have : 32 * (i : ℤ) + e.x - 32 * (w.length : ℤ) = e.x - 32 := by
      rw [← hil]; push_cast; ring
    rw [this]; exact h
  · left
    have hil : i + 1 < w.length := by
      have : i + 1 ≠ w.length := by simpa using hl
      omega
    refine ⟨i + 1, hil, ?_⟩
    have h1 : decide (i + 1 = 0) = false := by simp
    have : 32 * (i : ℤ) + e.x - 32 * ((i + 1 : ℕ) : ℤ) = e.x - 32 := by push_cast; ring
    rw [this, h1]; exact h _

/-- **Every emitted cell is a turned side-0 cell satisfying `SideOK`.** -/
theorem seedCells_sideOK (n : ℕ) {words : Fin 4 → List Bool}
    (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n) {r : Position 3}
    (hr : r ∈ seedCells n words) :
    ∃ k : Fin 4, ∃ q : Position 3, r = rho k q ∧ SideOK n (words k) (q 0) (q 1) (q 2) := by
  have hw := half_ge n
  have hL := Lz_nonneg n
  have hrho0 : ∀ q : Position 3, rho 0 q = q := by
    intro q; funext i; fin_cases i <;> rfl
  rcases List.mem_cons.mp hr with rfl | hr
  · refine ⟨0, _, (hrho0 _).symm, ?_⟩
    show SideOK n (words 0) 0 0 (-14)
    exact sideOK_axis n _ le_rfl (by omega) (by norm_num) (by norm_num)
  unfold seedRel at hr
  rcases List.mem_append.mp hr with ht | hr
  · unfold trunk at ht
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
    have hj' := List.mem_range.mp hj
    refine ⟨0, _, (hrho0 _).symm, ?_⟩
    simp only [Tile.Construction.Seed.MacroSeedCensus.pos, Matrix.cons_val_zero,
        Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    exact sideOK_axis n _ le_rfl (by omega) (by omega) (by omega)
  · obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp hr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hk
    refine ⟨k, q, rfl, ?_⟩
    rcases List.mem_append.mp hq with hq | hq
    · exact sideOK_lane n _ hq
    · exact sideOK_residue n (hlen k) hq

variable {SL : Type} [DecidableEq SL]

/-- **A6's `SeedLayout` for the emitted macroseed**, for every `n`. -/
theorem seedLayout_of_cells {n : ℕ} {p₀ : Position 3} {U : System 3 SL}
    {words : Fin 4 → List Bool} (hlen : ∀ k, (words k).length =
        Tile.Construction.Model.Scale.wordLengthR5 n)
    (h : SeedCellsAt n p₀ U words) : SeedLayout n p₀ U := by
  intro p hp
  obtain ⟨r, hr, rfl⟩ := h p hp
  obtain ⟨k, q, rfl, hx0, hx1, hy0, hy1, hz0, hz1, hax, -⟩ := seedCells_sideOK n hlen hr
  have hw := half_ge n
  rcases lt_trichotomy (q 1) (Tile.Construction.Model.Repr.halfScale n) with hq | hq | hq
  · obtain ⟨hx, hz⟩ := hax hq.le
    fin_cases k <;> first
      | exact ⟨_, List.getElem_mem (show 0 < (seedBoxes n).length by simp [seedBoxes]), _,
          by simp [seedBoxes, InBox, rho, Tile.Construction.Seed.MacroSeedCensus.pos]; omega, rfl⟩
      | exact ⟨_, List.getElem_mem (show 1 < (seedBoxes n).length by simp [seedBoxes]), _,
          by simp [seedBoxes, InBox, rho, Tile.Construction.Seed.MacroSeedCensus.pos]; omega, rfl⟩
      | exact ⟨_, List.getElem_mem (show 2 < (seedBoxes n).length by simp [seedBoxes]), _,
          by simp [seedBoxes, InBox, rho, Tile.Construction.Seed.MacroSeedCensus.pos]; omega, rfl⟩
      | exact ⟨_, List.getElem_mem (show 3 < (seedBoxes n).length by simp [seedBoxes]), _,
          by simp [seedBoxes, InBox, rho, Tile.Construction.Seed.MacroSeedCensus.pos]; omega, rfl⟩
      | exact ⟨_, List.getElem_mem (show 4 < (seedBoxes n).length by simp [seedBoxes]), _,
          by simp [seedBoxes, InBox, rho, Tile.Construction.Seed.MacroSeedCensus.pos]; omega, rfl⟩
      | exact ⟨_, List.getElem_mem (show 5 < (seedBoxes n).length by simp [seedBoxes]), _,
          by simp [seedBoxes, InBox, rho, Tile.Construction.Seed.MacroSeedCensus.pos]; omega, rfl⟩
      | exact ⟨_, List.getElem_mem (show 6 < (seedBoxes n).length by simp [seedBoxes]), _,
          by simp [seedBoxes, InBox, rho, Tile.Construction.Seed.MacroSeedCensus.pos]; omega, rfl⟩
      | exact ⟨_, List.getElem_mem (show 7 < (seedBoxes n).length by simp [seedBoxes]), _,
          by simp [seedBoxes, InBox, rho, Tile.Construction.Seed.MacroSeedCensus.pos]; omega, rfl⟩
  · obtain ⟨hx, hz⟩ := hax hq.le
    fin_cases k <;> first
      | exact ⟨_, List.getElem_mem (show 0 < (seedBoxes n).length by simp [seedBoxes]), _,
          by simp [seedBoxes, InBox, rho, Tile.Construction.Seed.MacroSeedCensus.pos]; omega, rfl⟩
      | exact ⟨_, List.getElem_mem (show 1 < (seedBoxes n).length by simp [seedBoxes]), _,
          by simp [seedBoxes, InBox, rho, Tile.Construction.Seed.MacroSeedCensus.pos]; omega, rfl⟩
      | exact ⟨_, List.getElem_mem (show 2 < (seedBoxes n).length by simp [seedBoxes]), _,
          by simp [seedBoxes, InBox, rho, Tile.Construction.Seed.MacroSeedCensus.pos]; omega, rfl⟩
      | exact ⟨_, List.getElem_mem (show 3 < (seedBoxes n).length by simp [seedBoxes]), _,
          by simp [seedBoxes, InBox, rho, Tile.Construction.Seed.MacroSeedCensus.pos]; omega, rfl⟩
      | exact ⟨_, List.getElem_mem (show 4 < (seedBoxes n).length by simp [seedBoxes]), _,
          by simp [seedBoxes, InBox, rho, Tile.Construction.Seed.MacroSeedCensus.pos]; omega, rfl⟩
      | exact ⟨_, List.getElem_mem (show 5 < (seedBoxes n).length by simp [seedBoxes]), _,
          by simp [seedBoxes, InBox, rho, Tile.Construction.Seed.MacroSeedCensus.pos]; omega, rfl⟩
      | exact ⟨_, List.getElem_mem (show 6 < (seedBoxes n).length by simp [seedBoxes]), _,
          by simp [seedBoxes, InBox, rho, Tile.Construction.Seed.MacroSeedCensus.pos]; omega, rfl⟩
      | exact ⟨_, List.getElem_mem (show 7 < (seedBoxes n).length by simp [seedBoxes]), _,
          by simp [seedBoxes, InBox, rho, Tile.Construction.Seed.MacroSeedCensus.pos]; omega, rfl⟩
  · fin_cases k <;> first
      | exact ⟨_, List.getElem_mem (show 0 < (seedBoxes n).length by simp [seedBoxes]), _,
          by simp [seedBoxes, InBox, rho, Tile.Construction.Seed.MacroSeedCensus.pos]; omega, rfl⟩
      | exact ⟨_, List.getElem_mem (show 1 < (seedBoxes n).length by simp [seedBoxes]), _,
          by simp [seedBoxes, InBox, rho, Tile.Construction.Seed.MacroSeedCensus.pos]; omega, rfl⟩
      | exact ⟨_, List.getElem_mem (show 2 < (seedBoxes n).length by simp [seedBoxes]), _,
          by simp [seedBoxes, InBox, rho, Tile.Construction.Seed.MacroSeedCensus.pos]; omega, rfl⟩
      | exact ⟨_, List.getElem_mem (show 3 < (seedBoxes n).length by simp [seedBoxes]), _,
          by simp [seedBoxes, InBox, rho, Tile.Construction.Seed.MacroSeedCensus.pos]; omega, rfl⟩
      | exact ⟨_, List.getElem_mem (show 4 < (seedBoxes n).length by simp [seedBoxes]), _,
          by simp [seedBoxes, InBox, rho, Tile.Construction.Seed.MacroSeedCensus.pos]; omega, rfl⟩
      | exact ⟨_, List.getElem_mem (show 5 < (seedBoxes n).length by simp [seedBoxes]), _,
          by simp [seedBoxes, InBox, rho, Tile.Construction.Seed.MacroSeedCensus.pos]; omega, rfl⟩
      | exact ⟨_, List.getElem_mem (show 6 < (seedBoxes n).length by simp [seedBoxes]), _,
          by simp [seedBoxes, InBox, rho, Tile.Construction.Seed.MacroSeedCensus.pos]; omega, rfl⟩
      | exact ⟨_, List.getElem_mem (show 7 < (seedBoxes n).length by simp [seedBoxes]), _,
          by simp [seedBoxes, InBox, rho, Tile.Construction.Seed.MacroSeedCensus.pos]; omega, rfl⟩

open Tile.Construction.Model.ServiceInstallLayout (slice Payload)

open Tile.Construction.Model.ServiceModel

open Tile.Construction.Model.Witness (R5CodeData)

/-- `placeR5` in `at_` form. -/
theorem placeR5_eq_at (n : ℕ) (y₀ : Position 2) (r : Position 3) :
    Tile.Construction.Seed.MacroSeedDecode.placeR5 n y₀ r =
        at_ n (slice.embed y₀) (r 0, r 1, r 2) := by
  rw [Tile.Construction.Chain.RetentionSeedLayout.at_eq_origin_add]
  unfold Tile.Construction.Seed.MacroSeedDecode.placeR5
  congr 2
  funext i
  fin_cases i <;> rfl

variable {L : Type} [DecidableEq L] {platform : TilePlatform 3 L}
  {index : PlatformTileIndex platform} {code : CanonicalTargetCode 2} {hcode : code.Valid}

open Tile.Construction.Model.Witness in
/-- The per-code simulator starts from the decoded seed of its program. -/
theorem simulator_seedState (D : R5CodeData platform index code hcode) :
    D.simulator.seedState.1 = D.program.decodeSeed index := rfl

open Tile.Construction.Model.Witness in
/-- **The emitted program places exactly the emitted cells**: with the program's seed
list the `SEEDC` placement followed by placements of `seedRel` cells on the branch
templates and `resOrigin`, `SeedCellsAt` holds for the per-code simulator. -/
theorem seedCellsAt_emitted (D : R5CodeData platform index code hcode)
    (words : Fin 4 → List Bool) {y₀ : Position 2}
    {seedc : SeedPlacementCode} {rest : List SeedPlacementCode}
    (hprog : D.program.seed = seedc :: rest)
    (hseedc : seedc.position 3 = Tile.Construction.Seed.MacroSeedDecode.placeR5 D.n y₀
      (Tile.Construction.Race.Generated.cellPos Tile.Construction.Race.Race.centreCell))
    (hrest : ∀ e ∈ rest, ∃ r ∈ seedRel D.n branchTemplates (fun _ => resOrigin D.n) words,
      e.position 3 = Tile.Construction.Seed.MacroSeedDecode.placeR5 D.n y₀ r) :
    SeedCellsAt D.n (slice.embed y₀) D.simulator words := by
  intro p hp
  rw [simulator_seedState D] at hp
  obtain ⟨τ, hτ⟩ := Option.ne_none_iff_exists'.mp hp
  obtain ⟨entry, hmem, hpos, -⟩ := ProgramData.decodeSeed_eq_some hτ
  rw [hprog, List.mem_cons] at hmem
  rcases hmem with rfl | hmem
  · exact ⟨_, List.mem_cons_self .., by rw [← hpos, hseedc, placeR5_eq_at]⟩
  · obtain ⟨r, hr, hre⟩ := hrest entry hmem
    exact ⟨r, List.mem_cons_of_mem _ hr, by rw [← hpos, hre, placeR5_eq_at]⟩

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

/-- Every masked cell is an unmasked cell. -/
theorem mem_seedRel_of_mem_seedRelM {n : ℕ} {words : Fin 4 → List Bool} {mask : Fin 4 → Bool}
    {r : Position 3} (h : r ∈ seedRelM n words mask) :
    r ∈ seedRel n branchTemplates (fun _ => resOrigin n) words := by
  unfold seedRelM at h
  unfold seedRel
  rcases List.mem_append.mp h with h | h
  · exact List.mem_append_left _ h
  · obtain ⟨k, hk, hr⟩ := List.mem_flatMap.mp h
    split at hr
    · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, hk, hr⟩)
    · simp at hr

/-- **The list shape** consumed by `seedCellsAt_emitted` and `census_emitted`. -/
theorem r5SeedList_shape (n : ℕ) (y₀ : Position 2) (mask : Fin 4 → Bool)
    (words : Fin 4 → List Bool) (tidC : ℕ) (tid : Position 3 → ℕ) :
    (⟨posCode (placeR5 n y₀ centreRel), tidC⟩ : SeedPlacementCode).position 3 =
        placeR5 n y₀ centreRel ∧
      ∀ e ∈ (seedRelM n words mask).map
          (fun r => (⟨posCode (placeR5 n y₀ r), tid r⟩ : SeedPlacementCode)),
        ∃ r ∈ seedRel n branchTemplates (fun _ => resOrigin n) words,
          e.position 3 = placeR5 n y₀ r := by
  refine ⟨position_posCode _ _, fun e he => ?_⟩
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact ⟨r, mem_seedRel_of_mem_seedRelM hr, position_posCode _ _⟩

variable {L : Type} [DecidableEq L] {platform : TilePlatform 3 L}
  {index : PlatformTileIndex platform} {code : CanonicalTargetCode 2} {hcode : code.Valid}

/-- **`SeedCellsAt` for the emitted program.** -/
theorem seedCellsAt_r5 (D : R5CodeData platform index code hcode) {y₀ : Position 2}
    {mask : Fin 4 → Bool} {words : Fin 4 → List Bool} {tidC : ℕ} {tid : Position 3 → ℕ}
    (hprog : D.program.seed = r5SeedList D.n y₀ mask words tidC tid) :
    SeedCellsAt D.n (slice.embed y₀) D.simulator words :=
  seedCellsAt_emitted D words hprog (r5SeedList_shape D.n y₀ mask words tidC tid).1
    (r5SeedList_shape D.n y₀ mask words tidC tid).2

/-- **A6's `SeedLayout` for the emitted program**, words of length `L`. -/
theorem seedLayout_r5 (D : R5CodeData platform index code hcode) {y₀ : Position 2}
    {mask : Fin 4 → Bool} {words : Fin 4 → List Bool} {tidC : ℕ} {tid : Position 3 → ℕ}
    (hprog : D.program.seed = r5SeedList D.n y₀ mask words tidC tid)
    (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 D.n) :
    Tile.Construction.Chain.RetentionSeedLayout.SeedLayout D.n (slice.embed y₀) D.simulator :=
  seedLayout_of_cells hlen (seedCellsAt_r5 D hprog)

/-- **The centre census for the emitted program** (the A2/A3 input), given that the
seed table names the `SEEDC` tile `t₀` and the centre is `centerOff`. -/
theorem census_r5 (D : R5CodeData platform index code hcode)
    (hcenter : ∀ i, ((D.center i : Fin D.scale) : ℕ) =
        ((Tile.Construction.Model.Repr.centerOff D.n i : Fin _) : ℕ))
    {y₀ : Position 2} {mask : Fin 4 → Bool} {words : Fin 4 → List Bool} {tidC : ℕ}
        {tid : Position 3 → ℕ}
    {t₀ : TileType 2 (GluePort code.Label)}
    (hprog : D.program.seed = r5SeedList D.n y₀ mask words tidC tid)
    (htable : D.seedOf (index.decodeTileId tidC) = some t₀) :
    SeedCentreCensus D Tile.Construction.Encoding.GridLayout.slice y₀ t₀ :=
  Tile.Construction.Seed.MacroSeedCensus.census_emitted D hcenter
    (fun b f l e he => (branchTemplates_bounds b f l e he).2.2.2.2.2.2.1)
    (o := fun _ => resOrigin D.n) (fun _ => rfl) words hprog
    (r5SeedList_shape D.n y₀ mask words tidC tid).1 (r5SeedList_shape D.n y₀ mask words tidC tid).2
    htable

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

open Tile.Construction.Seed.MacroSeedBranch (branchTemplates branchTemplates_checks branchTemplates_bounds headEntry)

open Tile.Construction.Chain.RetentionHome (Lz)

theorem pos_inj {a b c a' b' c' : ℤ} (h : pos a b c = pos a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using congrFun h 0
  · simpa using congrFun h 1
  · simpa using congrFun h 2

theorem centreRel_eq : centreRel = pos 0 0 (-14) := by
  funext i; fin_cases i <;> rfl

theorem rho_eq (k : Fin 4) (p : Position 3) : rho k p = (qt k).rotatePosition p := by
  fin_cases k <;> funext i <;> fin_cases i <;> rfl

theorem rho_zero (p : Position 3) : rho 0 p = p := by
  funext i; fin_cases i <;> rfl

theorem rho_injective (k : Fin 4) : Function.Injective (rho k) := by
  intro p q h
  rw [rho_eq, rho_eq] at h
  exact (qt k).rotatePosition_injective h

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

section Centre

variable (mask : Fin 4 → Bool) (hC : ((centreM mask).map SeedCell.position).Nodup)

include hC

end Centre

section Piece

variable (n : ℕ) (w : List Bool) (hP : ((pieceM n w).map SeedCell.position).Nodup)

include hP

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

omit [DecidableEq L] hlen in
theorem mem_fullM_centre {c : SeedCell 3 ℕ} (hc : c ∈ centreM mask) :
    moveCell .zero (vOff n y₀) (ι ∘ sideLabel 0) c ∈ fullM ι n y₀ mask words :=
  List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩)

theorem raw_fullM_moved {k : QuarterTurn} {f : ℕ → L} {c : SeedCell 3 ℕ}
    (hc : moveCell k (vOff n y₀) f c ∈ fullM ι n y₀ mask words) :
    (fullM ι n y₀ mask words).raw (move k (vOff n y₀) c.position) =
      some (mapTile f (rotateTile k c.tile)) :=
  Manifest.raw_apply_of_mem_of_position_nodup hc (fullM_nodup hlen)

end Platform

section Hub

variable {L : Type} [DecidableEq L] {G : GluePhysics L}

variable {ι : ℕ × Fin 4 → L} {n : ℕ} {y₀ : Position 2} {mask : Fin 4 → Bool}
  {words : Fin 4 → List Bool}

end Hub

section Connect

variable {L : Type} [DecidableEq L] {G : GluePhysics L}
  {ι : ℕ × Fin 4 → L} {n : ℕ} {y₀ : Position 2} {mask : Fin 4 → Bool}
  {words : Fin 4 → List Bool}
  (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n)
  (hglue : ∀ a, 0 < G.strength (ι a))

include hlen hglue

end Connect

section Program

variable {L : Type} [DecidableEq L] {platform : TilePlatform 3 L}

theorem tidOf_some (index : PlatformTileIndex platform) {t : PhysicalTile 3 L}
    (h : t ∈ platform.tileSet) : tidOf index (some t) = (index.idOf t h : ℕ) := by
  simp only [tidOf, dif_pos h]

variable {index : PlatformTileIndex platform} {ι : ℕ × Fin 4 → L} {n : ℕ} {y₀ : Position 2}
  {mask : Fin 4 → Bool} {words : Fin 4 → List Bool}

variable (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n)
  (hstockC : ∀ t ∈ centreTiles mask, mapTile (ι ∘ sideLabel 0) t ∈ platform.tileSet)
  (hstockS : ∀ k, mask k = true → ∀ t, SideKey t →
    mapTile (ι ∘ sideLabel k) (rotateTile (qt k) t) ∈ platform.tileSet)

include hlen hstockC hstockS

end Program

end Tile.Construction.Seed.MacroSeedValid



end

-- source: Tile.Construction.Seed.MacroSeedSupport
section

set_option autoImplicit false

namespace Tile.Construction.Seed.MacroSeedSupport

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Chain.RetentionHome (vec)

open Tile.Construction.Chain.RetentionCommit (blockIndex_at)

open Tile.Construction.Chain.RetentionSeedLayout

open Tile.Construction.Seed.MacroSeedDecode (SeedSupport)

/-- Every layout box names the seed block or one horizontal face neighbour.
This checks the eight explicit offsets without commuting rotations with the
half-open block-index operation. -/
theorem seedBox_withinOneFace (n : ℕ) {B : SeedBox} (hB : B ∈ seedBoxes n)
    (q : Position 3) : WithinOneFace (q + vec B.K) q := by
  have h : WithinOneFace (vec B.K) (0 : Position 3) := by
    simp only [seedBoxes, List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · apply Or.inl
      ext i
      fin_cases i <;> rfl
    · refine Or.inr ⟨⟨1, .negative⟩, ?_⟩
      ext i
      fin_cases i <;> simp [Position.translate, Direction.step, AxisSign.coefficient, vec]
    · apply Or.inl
      ext i
      fin_cases i <;> rfl
    · refine Or.inr ⟨⟨0, .positive⟩, ?_⟩
      ext i
      fin_cases i <;> simp [Position.translate, Direction.step, AxisSign.coefficient, vec]
    · apply Or.inl
      ext i
      fin_cases i <;> rfl
    · refine Or.inr ⟨⟨1, .positive⟩, ?_⟩
      ext i
      fin_cases i <;> simp [Position.translate, Direction.step, AxisSign.coefficient, vec]
    · apply Or.inl
      ext i
      fin_cases i <;> rfl
    · refine Or.inr ⟨⟨0, .negative⟩, ?_⟩
      ext i
      fin_cases i <;> simp [Position.translate, Direction.step, AxisSign.coefficient, vec]
  simpa [Position.translate] using h.translate q

variable {L : Type} [DecidableEq L] {platform : TilePlatform 3 L}
  {index : PlatformTileIndex platform} {code : CanonicalTargetCode 2} {hcode : code.Valid}

/-- The affine seed layout implies the exact support predicate consumed by
`Tile.Construction.Seed.MacroSeedDecode.seedFields_of_census`. Each occupied cell has the block
index specified by its box, and that offset is zero or one signed coordinate step. -/
theorem seedSupport_of_layout {D : R5CodeData platform index code hcode}
    {slice : SliceEmbedding 2 3} {y₀ : Position 2}
    (h : SeedLayout D.n (slice.embed y₀) D.simulator) : SeedSupport D slice y₀ := by
  intro p hp
  obtain ⟨B, hB, r, hr, rfl⟩ := h p hp
  rw [D.scale_eq, at_local D.n (slice.embed y₀) B.K r,
    blockIndex_at D.n _ (seedBox_ok D.n hB hr).1]
  exact seedBox_withinOneFace D.n hB _

/-- Every emitted R5 seed with the prescribed word lengths is supported in the
seed block and its face neighbours, for every size and productive-side mask. -/
theorem seedSupport_r5 (D : R5CodeData platform index code hcode) {y₀ : Position 2}
    {mask : Fin 4 → Bool} {words : Fin 4 → List Bool} {tidC : ℕ} {tid : Position 3 → ℕ}
    (hprog : D.program.seed = Tile.Construction.Seed.MacroSeedProgram.r5SeedList D.n y₀ mask words
        tidC tid)
    (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 D.n) :
    SeedSupport D Tile.Construction.Encoding.GridLayout.slice y₀ :=
  seedSupport_of_layout (Tile.Construction.Seed.MacroSeedProgram.seedLayout_r5 D hprog hlen)

end Tile.Construction.Seed.MacroSeedSupport



end

-- source: Tile.Construction.Seed.CodeBuilderSeedDecoder
section

set_option autoImplicit false

namespace Tile.Construction.Seed.CodeBuilderSeedDecoder

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Seed.MacroSeedValid

open Tile.Construction.Seed.MacroSeedGlue (mapTile)

variable {L : Type} [DecidableEq L]

/-- The emitted centre's program id decodes to the native `SEEDC` tile for
every scale and word family of the prescribed length. Manifest uniqueness
identifies the centre tile, and the platform index round trip recovers it.
This supplies the physical-id equation needed by
`Tile.Construction.Seed.MacroSeedProgram.census_r5`; only centre stock membership is used. -/
theorem decodeTileId_r5Tid_centre {platform : TilePlatform 3 L}
    (index : PlatformTileIndex platform) (ι : ℕ × Fin 4 → L)
    (n : ℕ) (y₀ : Position 2) (mask : Fin 4 → Bool) (words : Fin 4 → List Bool)
    (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n)
    (hstockC : ∀ t ∈ centreTiles mask,
      mapTile (ι ∘ sideLabel 0) t ∈ platform.tileSet) :
    index.decodeTileId
        (r5Tid index ι n y₀ mask words Tile.Construction.Seed.MacroSeedProgram.centreRel) =
      seedCTile ι := by
  have hraw : (fullM ι n y₀ mask words).raw
      (Tile.Construction.Seed.MacroSeedDecode.placeR5 n y₀
          Tile.Construction.Seed.MacroSeedProgram.centreRel) =
        some (seedCTile ι) := by
    simpa only [move_zero_eq, Tile.Construction.Native.rotateTile_zero, seedCTile] using
      (raw_fullM_moved (ι := ι) (n := n) (y₀ := y₀) (mask := mask) (words := words)
        hlen (c := ⟨Tile.Construction.Seed.MacroSeedProgram.centreRel, seedcE.tile⟩)
        (mem_fullM_centre (by simp [centreM])))
  have hstock : seedCTile ι ∈ platform.tileSet :=
    hstockC seedcE.tile (by simp [centreTiles])
  rw [r5Tid, hraw, tidOf_some index hstock,
    index.decodeTileId_of_lt (index.idOf (seedCTile ι) hstock).isLt]
  exact index.tileOf_idOf hstock

end Tile.Construction.Seed.CodeBuilderSeedDecoder



end

-- source: Tile.Construction.Seed.CodeBuilderSeedFields
section

set_option autoImplicit false

namespace Tile.Construction.Seed.CodeBuilderSeedFields

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Seed.MacroSeedValid

open Tile.Construction.Seed.MacroSeedGlue (mapTile)

open Tile.Construction.Seed.CodeBuilderSeedDecoder (seedCTile decodeTileId_r5Tid_centre)

variable {L : Type} [DecidableEq L] {platform : TilePlatform 3 L}
  {index : PlatformTileIndex platform} {code : CanonicalTargetCode 2} {hcode : code.Valid}

/-- For any singleton target seed, an emitted R5 seed whose installed decoder
names SEEDC has all three seed residual fields. The centre's physical tile id
is recovered from the manifest; the remaining cells are handled by the
uniform census and support theorems. No SELECT or race table is synthesized
by this conditional consumer. -/
theorem seedFields_of_emitted_proof (D : R5CodeData platform index code hcode)
    {e : PositionCode × ℕ} (hseed : code.seed = [e])
    (ι : ℕ × Fin 4 → L) (mask : Fin 4 → Bool) (words : Fin 4 → List Bool)
    (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 D.n)
    (hstockC : ∀ t ∈ centreTiles mask,
      mapTile (ι ∘ sideLabel 0) t ∈ platform.tileSet)
    (hcenter : ∀ i, ((D.center i : Fin D.scale) : ℕ) =
      ((Tile.Construction.Model.Repr.centerOff D.n i : Fin _) : ℕ))
    (hprog : D.program.seed = Tile.Construction.Seed.MacroSeedProgram.r5SeedList D.n (e.1.decode 2)
        mask words
      (r5Tid index ι D.n (e.1.decode 2) mask words
          Tile.Construction.Seed.MacroSeedProgram.centreRel)
      (r5Tid index ι D.n (e.1.decode 2) mask words))
    (hseedC : D.seedOf (seedCTile ι) = some (code.tileOfId e.2)) :
    D.representation.represented Tile.Construction.Encoding.GridLayout.slice D.simulator.seed =
        (code.system hcode).seed ∧
      D.representation.AnchorDecoded Tile.Construction.Encoding.GridLayout.slice D.anchor
          D.simulator.seed ∧
      System.StatewiseHolds D.simulator
        (Tile.Blocks.DynamicalObligations.BlockNearRepresented D.representation
            Tile.Construction.Encoding.GridLayout.slice
          D.simulator)
        D.simulator.seedState := by
  apply Tile.Construction.Seed.MacroSeedDecode.seedFields_of_census hseed
  · apply Tile.Construction.Seed.MacroSeedProgram.census_r5 D hcenter hprog
    rw [decodeTileId_r5Tid_centre index ι D.n (e.1.decode 2) mask words hlen hstockC]
    exact hseedC
  · exact Tile.Construction.Seed.MacroSeedSupport.seedSupport_r5 D hprog hlen

end Tile.Construction.Seed.CodeBuilderSeedFields



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Seed in
open Tile.Construction.Seed.CodeBuilderSeedFields in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Construction.Model.Witness (R5CodeData) in
open Tile.Construction.Seed.MacroSeedValid in
open Tile.Construction.Seed.MacroSeedGlue (mapTile) in
open Tile.Construction.Seed.CodeBuilderSeedDecoder (seedCTile) in
theorem solution :
    ∀ {L : Type} [DecidableEq L] {platform : TilePlatform 3 L} {index : PlatformTileIndex platform} {code : CanonicalTargetCode 2} {hcode : code.Valid} (D : R5CodeData platform index code hcode)
    {e : PositionCode × ℕ} (hseed : code.seed = [e])
    (ι : ℕ × Fin 4 → L) (mask : Fin 4 → Bool) (words : Fin 4 → List Bool)
    (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 D.n)
    (hstockC : ∀ t ∈ centreTiles mask,
      mapTile (ι ∘ sideLabel 0) t ∈ platform.tileSet)
    (hcenter : ∀ i, ((D.center i : Fin D.scale) : ℕ) =
      ((Tile.Construction.Model.Repr.centerOff D.n i : Fin _) : ℕ))
    (hprog : D.program.seed = Tile.Construction.Seed.MacroSeedProgram.r5SeedList D.n (e.1.decode 2)
        mask words
      (r5Tid index ι D.n (e.1.decode 2) mask words
          Tile.Construction.Seed.MacroSeedProgram.centreRel)
      (r5Tid index ι D.n (e.1.decode 2) mask words))
    (hseedC : D.seedOf (seedCTile ι) = some (code.tileOfId e.2)),
    D.representation.represented Tile.Construction.Encoding.GridLayout.slice D.simulator.seed =
        (code.system hcode).seed ∧
      D.representation.AnchorDecoded Tile.Construction.Encoding.GridLayout.slice D.anchor
          D.simulator.seed ∧
      System.StatewiseHolds D.simulator
        (Tile.Blocks.DynamicalObligations.BlockNearRepresented D.representation
            Tile.Construction.Encoding.GridLayout.slice
          D.simulator)
        D.simulator.seedState :=
  @Tile.Construction.Seed.CodeBuilderSeedFields.seedFields_of_emitted_proof
end
