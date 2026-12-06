-- Prove2me | solution 1 for Tile.Construction.Prefix.StationContact.base_yp
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-27T18:42:52.855445+00:00
-- url     : https://prove2.me/submissions/db045a10-a865-470a-938b-d9673e6fe5d1

import Definitions.hex_15.hex_c2.Def_Tile_Construction_Family_FChainLft_grp
import Theorems.hex_a1.hex_25.Thm_Tile_Construction_Family_OwnedSplit_fine_split
import Theorems.hex_3c.hex_6e.Thm_Tile_Construction_Prefix_PrefixeTypedProbe_probe_label_off
import Theorems.hex_ee.hex_01.Thm_Tile_Construction_Family_OwnedPresent_oddPresents
import Theorems.hex_a1.hex_6e.Thm_Tile_Construction_FrameZero_ReaderDrop_old_fibre_empty_of_disjoint
import Theorems.hex_4f.hex_a5.Thm_Tile_Construction_Prefix_PrefixeTypedProbe_reset_off
import Definitions.hex_34.hex_de.Def_Tile_Construction_Prefix_PrefixeTypedOwned_grp
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Infix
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
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Prelude
import Lean
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Init.Core
import Std.Data.String.ToNat
import Init.Data.Char.Basic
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
import Mathlib.Computability.Primrec.List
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
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.String.Lemmas.Splits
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
import Init.System.IO
import Init.Tactics
import Init.Util
import Init.WF
import Init.WFExtrinsicFix
import Lean.Elab.DocString.Builtin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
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
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Lean.Elab.Tactic
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Tauto

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Family.OwnedSplit (macro-body dependencies)
section

namespace Tile.Construction.Family.OwnedSplit

theorem toString_zero : toString (0 : Nat) = "0" := rfl

theorem toString_one : toString (1 : Nat) = "1" := rfl

end Tile.Construction.Family.OwnedSplit

end

-- source: Tile.Construction.Prefix.NorthStationHeads
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.NorthStationHeads

/-- The character list of a head of `H` is in `HL`. -/
theorem mem_of_map {H : List String} {HL : List (List Char)} (hH : H.map String.toList = HL)
    {s : String} (hs : s ∈ H) : s.toList ∈ HL := by
  rw [← hH]
  exact List.mem_map.mpr ⟨s, hs, rfl⟩

/-- A stem prefix-incomparable with every character list of `HL` is prefix-incomparable with
every head of `H` (the unfolded `Tile.Construction.Family.OwnedCore.Sep p H`). -/
theorem sep_of_charSep {H : List String} {HL : List (List Char)}
    (hH : H.map String.toList = HL) {p : String}
    (h : ∀ c ∈ HL, ¬ p.toList <+: c ∧ ¬ c <+: p.toList) :
    ∀ s ∈ H, ¬ p.toList <+: s.toList ∧ ¬ s.toList <+: p.toList :=
  fun _ hs => h _ (mem_of_map hH hs)

/-- The strings of character lists have those character lists. -/
theorem map_toList_ofList : ∀ L : List (List Char), (L.map String.ofList).map String.toList = L
  | [] => rfl
  | c :: L => by rw [List.map_cons, List.map_cons, String.toList_ofList, map_toList_ofList L]

/-- Two string lists with the same character lists are equal. -/
theorem eq_of_map_toList {H H' : List String} {HL : List (List Char)}
    (hH : H.map String.toList = HL) (hH' : H'.map String.toList = HL) : H = H' :=
  List.map_injective_iff.mpr (fun _ _ h => String.toList_injective h)
    (hH.trans hH'.symm)

end Tile.Construction.Prefix.NorthStationHeads



end

-- source: Tile.ATAM.Frontier
section

namespace Tile

namespace ATAM

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

variable [DecidableEq (Geometry.Position d)]

omit [DecidableEq (Geometry.Position d)] in
theorem mem_incomingTiles {S : System d Label} {u t : TileType d (GluePort Label)}
    {e : Geometry.Direction d} :
    t ∈ incomingTiles S u e ↔
      t ∈ S.tileSet ∧ 0 < S.glue.interactionLaw.strength (t e.opposite) (u e) := by
  simp [incomingTiles]

variable [DecidableEq (TileType d (GluePort Label))]

end ATAM

end Tile



end

-- source: Tile.Construction.Family.Inventory
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

attribute [instance] Tile.Construction.Family.Family.fintype

namespace Family

variable {Label : Type} [DecidableEq Label]

theorem gen_mem_stock (F : Family Label) (i : F.Index) : F.gen i ∈ F.stock :=
  mem_stock.2 ⟨i, rfl⟩

theorem mem_fibre {F : Family Label} {e : Direction 3} {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ F.fibre e p ↔ t ∈ F.stock ∧ t e = p :=
  Finset.mem_filter

set_option backward.isDefEq.respectTransparency false in
theorem stock_ofFinset (T : Finset (PhysicalTile 3 Label)) : (ofFinset T).stock = T := by
  ext t
  simp only [stock, ofFinset, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨s, hs⟩ => hs ▸ s.2, fun ht => ⟨⟨t, ht⟩, rfl⟩⟩

theorem stock_ofList (l : List (PhysicalTile 3 Label)) : (ofList l).stock = l.toFinset :=
  stock_ofFinset _

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Prefix.Index
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Index

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {Label : Type} [DecidableEq Label]

attribute [instance] Recipe.finite

namespace Recipe

variable (R : Recipe Label)

@[simp] theorem family_stock : R.family.stock = R.stock :=
    Tile.Construction.Family.Family.stock_ofFinset R.stock

theorem mem_stock_iff {t : PhysicalTile 3 Label} :
    t ∈ R.stock ↔ ∃ r : R.RawIndex, R.faces r = t := by
  simp [stock]

theorem gen_surjective (i : R.Index) : ∃ r : R.RawIndex, R.faces r = R.gen i :=
  R.mem_stock_iff.mp i.2

end Recipe

end Tile.Construction.Prefix.Index



end

-- source: Tile.Construction.Labels.LegSource
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LegSource

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Every live constructor face has a label from the finite source grammar. -/
theorem tile_face (r : Role) (e : Direction 3) (s : String)
    (h : tile r e = some s) : ∃ l : Label, s = spell l := by
  unfold tile Tile.Construction.Family.FamiliesSmall.mk at h
  split_ifs at h <;>
    obtain ⟨l,_,hl⟩ := Option.map_eq_some_iff.mp h <;> exact ⟨l,hl.symm⟩

end Tile.Construction.Labels.LegSource



end

-- source: Tile.Construction.Prefix.PrefixeTypedOff
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixeTypedOff

/-- `Off` is stable under appending. -/
theorem Off.append {ℓ : String} (h : Off ℓ) (x : String) : Off (ℓ ++ x) := by
  intro rest c hc hpre
  rw [String.toList_append, List.append_assoc] at hpre
  exact h _ c hc hpre

/-- The label itself has no fine odd head. -/
theorem Off.clear {ℓ : String} (h : Off ℓ) : ∀ c ∈ oddHeadsC, ¬ c <+: ℓ.toList := by
  intro c hc hpre
  apply h [] c hc
  rw [List.append_nil]
  exact hpre

end Tile.Construction.Prefix.PrefixeTypedOff



end

-- source: Tile.Construction.Family.OwnedSpellInjChars
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSpellInjChars

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

theorem paritySpell_eq (p : Parity) : paritySpell p = String.ofList (parityChars p) := by
  cases p <;> rfl

theorem bitSpell_eq (b : Bool) : bitSpell b = String.ofList (boolChars b) := by
  cases b <;> rfl

theorem toString_eq (n : Nat) : toString n = String.ofList (natChars n) := (rfl)

theorem bitsCode_eq : ∀ w : List Bool, bitsCode w = String.ofList (bitsChars w)
  | [] => by rfl
  | false :: xs => by
      rewrite [bitsCode, bitsChars, String.ofList_append, bitsCode_eq xs]
      rfl
  | true :: xs => by
      rewrite [bitsCode, bitsChars, String.ofList_append, bitsCode_eq xs]
      rfl

theorem sourceName_eq (s : State) : sourceName s = String.ofList (nameChars s) := by
  cases s with
  | head => rfl
  | bad => rfl
  | done => rfl
  | d0 p =>
      change "Q6SER.D0.0.0.p" ++ bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'D', '0', '.', '0', '.', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | d1 p =>
      change "Q6SER.D1.0.0.p" ++ bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'D', '1', '.', '0', '.', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | mark p =>
      change "Q6SER.MARK.0.0.p" ++ bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'M', 'A', 'R', 'K', '.', '0', '.', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | a i saved p =>
      change "Q6SER.A." ++ toString (i.val + 1) ++ "." ++ bitSpell saved ++ ".p" ++
          bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'A', '.'] ++ natChars (i.val + 1) ++ ['.'] ++
          boolChars saved ++ ['.', 'p'] ++ bitsChars p.1)
      repeat rewrite [String.ofList_append]
      rewrite [toString_eq, bitSpell_eq, bitsCode_eq]
      rfl
  | b i p =>
      change "Q6SER.B." ++ toString (i.val + 1) ++ ".0.p" ++ bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'B', '.'] ++ natChars (i.val + 1) ++ ['.', '0', '.', 'p'] ++
          bitsChars p.1)
      repeat rewrite [String.ofList_append]
      rewrite [toString_eq, bitsCode_eq]
      rfl
  | body p =>
      change "Q6SER.BODY.15.0.p" ++ bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'B', 'O', 'D', 'Y', '.', '1', '5', '.', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | probe p =>
      change "Q6SER.P.15.0.p" ++ bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'P', '.', '1', '5', '.', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | ending p =>
      change "Q6SER.E.15.0.p" ++ bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'E', '.', '1', '5', '.', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl

theorem stateSpell_eq (p : Parity) (s : State) :
    stateSpell p s = String.ofList (stateChars p s) := by
  unfold stateSpell stateChars
  rewrite [String.ofList_append, String.ofList_append, paritySpell_eq, sourceName_eq]
  rfl

theorem transitionSpell_eq (tr : Transition) :
    transitionSpell tr = String.ofList (transitionChars tr) := by
  unfold transitionSpell transitionChars
  ((
      
          ((repeat rewrite [String.ofList_append]);
           (repeat rewrite [paritySpell_eq]);
           (repeat rewrite [bitSpell_eq]);
           (repeat rewrite [stateSpell_eq]);
           (repeat rewrite [sourceName_eq]);
           (repeat rewrite [toString_eq]);
           rfl)))

theorem northPortSpell_eq (port : NorthPort) :
    northPortSpell port = String.ofList (northPortChars port) := by
  cases port with
  | store tr edge =>
      cases edge <;>
        (dsimp only [northPortSpell, northPortChars, northBase, northBaseChars, storeEdgeChars]
         repeat rewrite [String.ofList_append]
         rewrite [transitionSpell_eq]
         rfl)
  | bridge tr number outgoing =>
      cases outgoing <;>
        (dsimp only [northPortSpell, northPortChars]
         repeat rewrite [String.ofList_append]
         rewrite [transitionSpell_eq, toString_eq]
         rfl)
  | lo p s n =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | ln p s n =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | bi p s =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | cp p s =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | branch p s b =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | q p s b =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | d p s b =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | sa p s b =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | northPath tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      rfl
  | evenJog tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      rfl
  | evenDrop tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      rfl
  | oddRepair tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      rfl
  | returnPath tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      rfl

theorem guidePortSpell_eq (p : Parity) (s : State) (g : GuidePort) :
    guidePortSpell p s g = String.ofList (guidePortChars p s g) := by
  cases g with
  | entrance =>
      dsimp only [guidePortSpell, guidePortChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | edge i =>
      dsimp only [guidePortSpell, guidePortChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | fork =>
      dsimp only [guidePortSpell, guidePortChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))

theorem resetKeySpell_eq (k : ResetKey) :
    resetKeySpell k = String.ofList (resetKeyChars k) := by
  cases k with
  | complete => rfl
  | dormant s =>
      dsimp only [resetKeySpell, resetKeyChars]
      rewrite [String.ofList_append, sourceName_eq]
      rfl

/-- **The source spelling is `String.ofList` of its character form**, for every typed
station label. Symbolic: recursion on the `downDown` wrapper, constructor cases otherwise;
no label, state or index is enumerated. Each `change` exposes one branch of the recursive
`labelSpell` without generating its equation lemmas. -/
theorem labelSpell_eq : ∀ l : Label, labelSpell l = String.ofList (labelChars l)
  | .north g => northPortSpell_eq g
  | .downDown g => by
      change "z9-down[z9-down[" ++ labelSpell g ++ "]]" =
        String.ofList (['z', '9', '-', 'd', 'o', 'w', 'n', '[', 'z', '9', '-', 'd', 'o', 'w', 'n', '['] ++ labelChars g ++ [']', ']'])
      rewrite [String.ofList_append, String.ofList_append, labelSpell_eq g]
      rfl
  | .entryRoute => by rfl
  | .guide p s port => guidePortSpell_eq p s port
  | .resetStart p key => by
      change "c43-r1-reset-start[" ++ paritySpell p ++ "," ++ resetKeySpell key ++ "]" =
        String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '['] ++ parityChars p ++ [','] ++
          resetKeyChars key ++ [']'])
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [guidePortSpell_eq]);
               (repeat rewrite [resetKeySpell_eq]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | .doubleIn p s b => by
      change "c43-r1-Q6SER-double-in[" ++ paritySpell p ++ "," ++ sourceName s ++ "," ++
          bitSpell b ++ "]" =
        String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'R', '-', 'd', 'o', 'u', 'b', 'l', 'e', '-', 'i', 'n', '['] ++ parityChars p ++ [','] ++
          nameChars s ++ [','] ++ boolChars b ++ [']'])
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [guidePortSpell_eq]);
               (repeat rewrite [resetKeySpell_eq]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | .doubleOut p s b => by
      change "c43-r1-Q6SER-double-out[" ++ paritySpell p ++ "," ++ sourceName s ++ "," ++
          bitSpell b ++ "]" =
        String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'R', '-', 'd', 'o', 'u', 'b', 'l', 'e', '-', 'o', 'u', 't', '['] ++ parityChars p ++ [','] ++
          nameChars s ++ [','] ++ boolChars b ++ [']'])
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [guidePortSpell_eq]);
               (repeat rewrite [resetKeySpell_eq]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | .doubleEdge p s b i => by
      change "c43-r1-edge[Q6SER,double-store," ++ paritySpell p ++ "," ++ sourceName s ++
          "," ++ bitSpell b ++ "," ++ toString i.val ++ "]" =
        String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'Q', '6', 'S', 'E', 'R', ',', 'd', 'o', 'u', 'b', 'l', 'e', '-', 's', 't', 'o', 'r', 'e', ','] ++ parityChars p ++
          [','] ++ nameChars s ++ [','] ++ boolChars b ++ [','] ++
          natChars i.val ++ [']'])
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [guidePortSpell_eq]);
               (repeat rewrite [resetKeySpell_eq]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | .markIn p s => by
      change "c43-r1-Q6SEAL-mark[" ++ guidePortSpell p s GuidePort.entrance ++ "]" =
        String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'A', 'L', '-', 'm', 'a', 'r', 'k', '['] ++
          guidePortChars p s GuidePort.entrance ++ [']'])
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [guidePortSpell_eq]);
               (repeat rewrite [resetKeySpell_eq]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | .markEdge p s i => by
      change "c43-r1-edge[Q6SEAL,mark," ++ guidePortSpell p s GuidePort.entrance ++ "," ++
          toString i ++ "]" =
        String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'Q', '6', 'S', 'E', 'A', 'L', ',', 'm', 'a', 'r', 'k', ','] ++
          guidePortChars p s GuidePort.entrance ++ [','] ++ natChars i ++ [']'])
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [guidePortSpell_eq]);
               (repeat rewrite [resetKeySpell_eq]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | .backwriteIn => by rfl
  | .backwriteEdge i => by
      change "c43-r1-edge[Q6SER,backwrite,o," ++ toString i.val ++ "]" =
        String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'Q', '6', 'S', 'E', 'R', ',', 'b', 'a', 'c', 'k', 'w', 'r', 'i', 't', 'e', ',', 'o', ','] ++ natChars i.val ++
          [']'])
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [guidePortSpell_eq]);
               (repeat rewrite [resetKeySpell_eq]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | .backwriteResume => by rfl

end Tile.Construction.Family.OwnedSpellInjChars



end

-- source: Tile.Construction.Prefix.OddFamily
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.OddFamily

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.Spelling

/-- String stock membership retains a source-role witness. This makes no
injectivity claim about label spelling or physical tile identity. -/
theorem mem_stringFamily_stock_iff (t : PhysicalTile 3 String) :
    t ∈ stringFamily.stock ↔
      ∃ (s : State) (b : Bool) (q : Position 3) (a : PhysicalTile 3 Label),
        (q, a) ∈ stationPiece true s b ∧ physicalSpell a = t := by
  rw [Tile.Construction.Family.Family.mem_stock]
  constructor
  · rintro ⟨i, rfl⟩
    rcases (mem_stationFamily_stock_iff (stationTile i)).mp
        (Tile.Construction.Family.Family.gen_mem_stock stationFamily i) with ⟨s, b, q, hmem⟩
    exact ⟨s, b, q, stationTile i, hmem, rfl⟩
  · rintro ⟨s, b, q, a, hmem, rfl⟩
    obtain ⟨i, hi⟩ := Tile.Construction.Family.Family.mem_stock.mp
      ((mem_stationFamily_stock_iff a).mpr ⟨s, b, q, hmem⟩)
    exact ⟨i, by
      change physicalSpell (stationFamily.gen i) = physicalSpell a
      exact congrArg physicalSpell hi⟩

end Tile.Construction.Prefix.OddFamily



end

-- source: Tile.Construction.Prefix.WorkingReset
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.WorkingReset

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Index

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Return (xm xp ym yp zm zp)

open Tile.Construction.Prefix.Stitch (ResetPhase points producer finalDirection)

/-- Source-local fibre characterization keeps the geometric reset witness
rather than a generated stock row. Full-stock exclusion remains separate. -/
theorem mem_fibre_iff (d : Direction 3) (l : String) (t : PhysicalTile 3 String) :
    t ∈ family.fibre d (some l) ↔
      ∃ r : ResetRole, faces r = t ∧ t d = some l := by
  rw [Tile.Construction.Family.Family.mem_fibre]
  change (t ∈ recipe.family.stock ∧ t d = some l) ↔ _
  rw [Recipe.family_stock, Recipe.mem_stock_iff]
  exact ⟨fun ⟨⟨r,hr⟩,he⟩ => ⟨r,hr,he⟩, fun ⟨r,hr,he⟩ => ⟨⟨r,hr⟩,he⟩⟩

theorem head_receives : headTile ym = some resetEntry := by decide +kernel

/-- A fixed prefix character separates every private reset wire from the
public entry wire, independently of the path phase or edge number. -/
theorem prefix7_ne_entry (pre tail : String)
    (hlen : 7 < pre.toList.length)
    (hchar : pre.toList[7]? = some 'Q') :
    pre ++ tail ≠ resetEntry := by
  intro h
  have hc := congrArg (fun s : String => s.toList[7]?) h
  rw [String.toList_append, List.getElem?_append_left hlen, hchar] at hc
  have he : resetEntry.toList[7]? = some 'r' := by decide
  rw [he] at hc
  cases hc

theorem namespaceReset_ne_entry (l : String) : namespaceReset l ≠ resetEntry := by
  unfold namespaceReset
  simp only [String.append_assoc]
  exact prefix7_ne_entry _ _ (by decide) (by decide)

theorem edge_ne_entry (p : ResetPhase) (k : Nat) : edge p k ≠ resetEntry :=
  namespaceReset_ne_entry _

theorem finalLabel_ne_entry (p : ResetPhase) : finalLabel p ≠ resetEntry := by
  cases p <;> first | exact namespaceReset_ne_entry _ | decide

theorem firstLabel_entry_iff (p : ResetPhase) :
    firstLabel p = resetEntry ↔ p = .tail := by
  cases p <;> simp [firstLabel, namespaceReset_ne_entry]

/-- A serial reset tile can expose the public entry label only at the
first position of the tail phase. No path enumeration is used. -/
theorem resetTile_entry_source (p : ResetPhase) (i : Fin (points p).length)
    (d : Direction 3) (h : resetTile p i d = some resetEntry) :
    p = .tail ∧ i.val = 0 := by
  by_cases hi : i.val = 0
  · simp only [resetTile, hi, if_pos] at h
    split_ifs at h <;>
      simp only [Option.some.injEq, edge_ne_entry, finalLabel_ne_entry, reduceCtorEq] at h
    all_goals exact ⟨(firstLabel_entry_iff p).mp h, hi⟩
  · simp only [resetTile, hi, if_false] at h
    split_ifs at h <;>
      simp only [Option.some.injEq, edge_ne_entry, finalLabel_ne_entry, reduceCtorEq] at h

theorem resetFork_ne_entry (b : Bool) (d : Direction 3) :
    resetFork b d ≠ some resetEntry := by
  intro h
  cases b <;> simp only [resetFork, Bool.false_eq_true, if_false, if_true, firstLabel] at h <;>
    split_ifs at h <;> simp_all only [Option.some.injEq, namespaceReset_ne_entry, reduceCtorEq]

/-- Exact family-local receiver exclusion for the completed station's
public entry wire: the working-reset head is the sole physical receiver.
Other odd-stock families still need their own exclusion lemmas. -/
theorem entry_fibre : family.fibre ym (some resetEntry) = {headTile} := by
  ext t
  rw [mem_fibre_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨r, rfl, he⟩
    rcases r with ⟨p,i⟩ | b
    · obtain ⟨hp,hi⟩ := resetTile_entry_source p i ym he
      subst p
      have hi' : i = ⟨0, by decide⟩ := Fin.ext hi
      subst i
      rfl
    · exact False.elim (resetFork_ne_entry b ym he)
  · rintro rfl
    exact ⟨.inl ⟨.tail, ⟨0, by decide⟩⟩, rfl, head_receives⟩

end Tile.Construction.Prefix.WorkingReset



end

-- source: Tile.Construction.Family.OwnedSpellInjFree
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSpellInjFree

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Family.OwnedSpellInjChars

theorem free_of_all {a : List Char} (h : a.all fldB = true) : Free a :=
  fun c hc => List.all_eq_true.mp h c hc

theorem free_append {a b : List Char} (ha : Free a) (hb : Free b) : Free (a ++ b) :=
  fun c hc => (List.mem_append.mp hc).elim (ha c) (hb c)

theorem fld_of_digit {c : Char} (h : c.isDigit = true) : fldB c = true := by
  have h1 : c ≠ ',' := by rintro rfl; exact absurd h (by decide)
  have h2 : c ≠ ']' := by rintro rfl; exact absurd h (by decide)
  have h3 : c ≠ '@' := by rintro rfl; exact absurd h (by decide)
  simp [fldB, h1, h2, h3]

theorem digits_isDigit (n : Nat) : ∀ c ∈ natChars n, c.isDigit = true :=
  fun _ h => Nat.isDigit_of_mem_toDigits (by norm_num) (by norm_num) h

theorem free_nat (n : Nat) : Free (natChars n) :=
  fun c hc => fld_of_digit (digits_isDigit n c hc)

theorem free_bool (b : Bool) : Free (boolChars b) := by
  cases b <;> exact free_of_all (by decide)

theorem free_bits : ∀ w : List Bool, Free (bitsChars w)
  | [] => free_of_all (by decide)
  | false :: xs =>
      show Free (['0'] ++ bitsChars xs) from
        free_append (free_of_all (by decide)) (free_bits xs)
  | true :: xs =>
      show Free (['1'] ++ bitsChars xs) from
        free_append (free_of_all (by decide)) (free_bits xs)

/-- A source state name has no separator, bracket or `@`: literal stems, decimal counters
and bit words. -/
theorem free_name (s : State) : Free (nameChars s) := by
  cases s <;> dsimp only [nameChars] <;>
    repeat (first
      | exact free_bits _
      | exact free_nat _
      | exact free_bool _
      | apply free_append
      | exact free_of_all (by decide))

end Tile.Construction.Family.OwnedSpellInjFree



end

-- source: Tile.Construction.Family.OwnedSpellInjFields
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSpellInjFields

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Family.OwnedSpellInjChars

open Tile.Construction.Family.OwnedSpellInjFree

/-- **Field separation.** Two `P`-lists, each followed by a character outside `P`, that give
the same list are equal, and so are the remainders. -/
theorem sep_gen {P : Char → Prop} {d d' : Char} {r r' : List Char}
    (hd : ¬ P d) (hd' : ¬ P d') :
    ∀ a a' : List Char, (∀ c ∈ a, P c) → (∀ c ∈ a', P c) →
      a ++ d :: r = a' ++ d' :: r' → a = a' ∧ d :: r = d' :: r' := by
  intro a
  induction a with
  | nil =>
      intro a' _ ha' h
      cases a' with
      | nil => exact ⟨rfl, h⟩
      | cons c a' =>
          have h : d :: r = c :: (a' ++ d' :: r') := h
          have h1 : d = c := (List.cons.inj h).1
          subst h1
          exact absurd (ha' _ (List.mem_cons.mpr (Or.inl rfl))) hd
  | cons c a ih =>
      intro a' ha ha' h
      cases a' with
      | nil =>
          have h : c :: (a ++ d :: r) = d' :: r' := h
          have h1 : c = d' := (List.cons.inj h).1
          subst h1
          exact absurd (ha _ (List.mem_cons.mpr (Or.inl rfl))) hd'
      | cons c' a' =>
          have h : c :: (a ++ d :: r) = c' :: (a' ++ d' :: r') := h
          obtain ⟨h1, h2⟩ := List.cons.inj h
          obtain ⟨h3, h4⟩ := ih a' (fun x hx => ha x (List.mem_cons.mpr (Or.inr hx)))
            (fun x hx => ha' x (List.mem_cons.mpr (Or.inr hx))) h2
          exact ⟨by rw [h1, h3], h4⟩

/-- Separation of a delimiter-free field from a following `,` or `]`. -/
theorem field_sep {a a' : List Char} {d : Char} {r r' : List Char}
    (ha : Free a) (ha' : Free a') (hd : fldB d = false)
    (h : a ++ d :: r = a' ++ d :: r') : a = a' ∧ r = r' := by
  obtain ⟨h1, h2⟩ := sep_gen (P := fun c => fldB c = true) (by simp [hd]) (by simp [hd])
    a a' ha ha' h
  exact ⟨h1, (List.cons.inj h2).2⟩

theorem toDigits_inj {i j : ℕ} (h : Nat.toDigits 10 i = Nat.toDigits 10 j) : i = j := by
  have h' : toString i = toString j := congrArg String.ofList h
  simpa using h'

theorem nat_sep {n n' : ℕ} {d : Char} {r r' : List Char} (hd : d.isDigit = false)
    (h : natChars n ++ d :: r = natChars n' ++ d :: r') : n = n' ∧ r = r' := by
  obtain ⟨h1, h2⟩ := sep_gen (P := fun c => c.isDigit = true) (by simp [hd]) (by simp [hd])
    _ _ (digits_isDigit n) (digits_isDigit n') h
  exact ⟨toDigits_inj h1, (List.cons.inj h2).2⟩

theorem parity_sep {p p' : Parity} {d : Char} {r r' : List Char}
    (h : parityChars p ++ d :: r = parityChars p' ++ d :: r') : p = p' ∧ r = r' := by
  cases p <;> cases p'
  · exact ⟨rfl, (List.cons.inj (List.append_cancel_left h)).2⟩
  · exact absurd (List.cons.inj (show 'e' :: d :: r = 'o' :: d :: r' from h)).1 (by decide)
  · exact absurd (List.cons.inj (show 'o' :: d :: r = 'e' :: d :: r' from h)).1 (by decide)
  · exact ⟨rfl, (List.cons.inj (List.append_cancel_left h)).2⟩

theorem bool_sep {b b' : Bool} {d : Char} {r r' : List Char}
    (h : boolChars b ++ d :: r = boolChars b' ++ d :: r') : b = b' ∧ r = r' := by
  cases b <;> cases b'
  · exact ⟨rfl, (List.cons.inj (List.append_cancel_left h)).2⟩
  · exact absurd (List.cons.inj (show '0' :: d :: r = '1' :: d :: r' from h)).1 (by decide)
  · exact absurd (List.cons.inj (show '1' :: d :: r = '0' :: d :: r' from h)).1 (by decide)
  · exact ⟨rfl, (List.cons.inj (List.append_cancel_left h)).2⟩

theorem dir_inj {b b' : Bool} {r r' : List Char}
    (h : dirChars b ++ r = dirChars b' ++ r') : b = b' := by
  cases b <;> cases b'
  · rfl
  · exact absurd (List.cons.inj (show 'i' :: 'n' :: r = 'o' :: 'u' :: 't' :: r' from h)).1
      (by decide)
  · exact absurd (List.cons.inj (show 'o' :: 'u' :: 't' :: r = 'i' :: 'n' :: r' from h)).1
      (by decide)
  · rfl

theorem bitsChars_inj : ∀ w w' : List Bool, bitsChars w = bitsChars w' → w = w'
  | [], [], _ => rfl
  | [], false :: ys, h => by
      have h : ([] : List Char) = '0' :: bitsChars ys := h
      cases h
  | [], true :: ys, h => by
      have h : ([] : List Char) = '1' :: bitsChars ys := h
      cases h
  | false :: xs, [], h => by
      have h : '0' :: bitsChars xs = ([] : List Char) := h
      cases h
  | true :: xs, [], h => by
      have h : '1' :: bitsChars xs = ([] : List Char) := h
      cases h
  | false :: xs, false :: ys, h => by
      have h : '0' :: bitsChars xs = '0' :: bitsChars ys := h
      rw [bitsChars_inj xs ys (List.cons.inj h).2]
  | true :: xs, true :: ys, h => by
      have h : '1' :: bitsChars xs = '1' :: bitsChars ys := h
      rw [bitsChars_inj xs ys (List.cons.inj h).2]
  | false :: xs, true :: ys, h =>
      absurd (List.cons.inj (show '0' :: bitsChars xs = '1' :: bitsChars ys from h)).1
        (by decide)
  | true :: xs, false :: ys, h =>
      absurd (List.cons.inj (show '1' :: bitsChars xs = '0' :: bitsChars ys from h)).1
        (by decide)

theorem nameKey_eq (s : State) : nameKey (nameChars s) = nameIdx s := by
  cases s <;> rfl

/-- **Source state names are injective.** -/
theorem name_inj {s s' : State} (h : nameChars s = nameChars s') : s = s' := by
  have hk := congrArg nameKey h
  rw [nameKey_eq, nameKey_eq] at hk
  cases s with
  | head =>
      cases s' <;> simp [nameIdx] at hk
      rfl
  | bad =>
      cases s' <;> simp [nameIdx] at hk
      rfl
  | done =>
      cases s' <;> simp [nameIdx] at hk
      rfl
  | d0 p =>
      cases s' <;> simp [nameIdx] at hk
      rename_i p'
      dsimp only [nameChars] at h
      exact congrArg State.d0 (Subtype.ext (bitsChars_inj _ _ (List.append_cancel_left h)))
  | d1 p =>
      cases s' <;> simp [nameIdx] at hk
      rename_i p'
      dsimp only [nameChars] at h
      exact congrArg State.d1 (Subtype.ext (bitsChars_inj _ _ (List.append_cancel_left h)))
  | mark p =>
      cases s' <;> simp [nameIdx] at hk
      rename_i p'
      dsimp only [nameChars] at h
      exact congrArg State.mark (Subtype.ext (bitsChars_inj _ _ (List.append_cancel_left h)))
  | a i saved p =>
      cases s' <;> simp [nameIdx] at hk
      rename_i i' saved' p'
      dsimp only [nameChars] at h
      simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
        true_and] at h
      obtain ⟨hi, h⟩ := nat_sep (by decide) h
      obtain ⟨hs, h⟩ := bool_sep h
      have hp := bitsChars_inj _ _ (List.cons.inj h).2
      obtain rfl : i = i' := Fin.ext (by omega)
      subst hs
      obtain rfl : p = p' := Subtype.ext hp
      rfl
  | b i p =>
      cases s' <;> simp [nameIdx] at hk
      rename_i i' p'
      dsimp only [nameChars] at h
      simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
        true_and] at h
      obtain ⟨hi, h⟩ := nat_sep (by decide) h
      simp only [List.cons.injEq, true_and] at h
      obtain rfl : i = i' := Fin.ext (by omega)
      exact congrArg (State.b i) (Subtype.ext (bitsChars_inj _ _ h))
  | body p =>
      cases s' <;> simp [nameIdx] at hk
      rename_i p'
      dsimp only [nameChars] at h
      exact congrArg State.body (Subtype.ext (bitsChars_inj _ _ (List.append_cancel_left h)))
  | probe p =>
      cases s' <;> simp [nameIdx] at hk
      rename_i p'
      dsimp only [nameChars] at h
      exact congrArg State.probe (Subtype.ext (bitsChars_inj _ _ (List.append_cancel_left h)))
  | ending p =>
      cases s' <;> simp [nameIdx] at hk
      rename_i p'
      dsimp only [nameChars] at h
      exact congrArg State.ending (Subtype.ext (bitsChars_inj _ _ (List.append_cancel_left h)))

theorem name_sep {s s' : State} {d : Char} {r r' : List Char} (hd : fldB d = false)
    (h : nameChars s ++ d :: r = nameChars s' ++ d :: r') : s = s' ∧ r = r' := by
  obtain ⟨h1, h2⟩ := field_sep (free_name s) (free_name s') hd h
  exact ⟨name_inj h1, h2⟩

theorem state_sep {p p' : Parity} {s s' : State} {d : Char} {r r' : List Char}
    (hd : fldB d = false)
    (h : stateChars p s ++ d :: r = stateChars p' s' ++ d :: r') :
    p = p' ∧ s = s' ∧ r = r' := by
  dsimp only [stateChars] at h
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h
  obtain ⟨hp, h⟩ := parity_sep h
  obtain ⟨hs, h⟩ := name_sep hd (List.cons.inj h).2
  exact ⟨hp, hs, h⟩

/-- A transition key followed by `,` determines the transition. -/
theorem transition_sep {tr tr' : Transition} {r r' : List Char}
    (h : transitionChars tr ++ ',' :: r = transitionChars tr' ++ ',' :: r') :
    tr = tr' ∧ r = r' := by
  obtain ⟨p, c, rb, wb, n⟩ := tr
  obtain ⟨p', c', rb', wb', n'⟩ := tr'
  dsimp only [transitionChars] at h
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h
  obtain ⟨hp, h⟩ := parity_sep h
  obtain ⟨-, hc, h⟩ := state_sep (by decide) h
  obtain ⟨hr, h⟩ := bool_sep h
  obtain ⟨hw, h⟩ := bool_sep h
  obtain ⟨-, hn, hfin⟩ := state_sep (by decide) h
  subst hp hc hr hw hn
  exact ⟨rfl, hfin⟩

theorem storeKey_eq (e : StoreEdge) (r : List Char) :
    storeKey (storeEdgeChars e ++ r) = storeIdx e := by
  cases e <;> rfl

theorem storeEdge_sep {e e' : StoreEdge} {r r' : List Char}
    (h : storeEdgeChars e ++ r = storeEdgeChars e' ++ r') : e = e' ∧ r = r' := by
  have hk := congrArg storeKey h
  rw [storeKey_eq, storeKey_eq] at hk
  cases e <;> cases e' <;> simp [storeIdx] at hk <;>
    exact ⟨rfl, List.append_cancel_left h⟩

theorem resetKeyKey_eq (k : ResetKey) (r : List Char) :
    resetKeyKey (resetKeyChars k ++ r) = resetKeyIdx k := by
  cases k <;> rfl

theorem resetKey_sep {k k' : ResetKey} {d : Char} {r r' : List Char} (hd : fldB d = false)
    (h : resetKeyChars k ++ d :: r = resetKeyChars k' ++ d :: r') : k = k' ∧ r = r' := by
  have hk := congrArg resetKeyKey h
  rw [resetKeyKey_eq, resetKeyKey_eq] at hk
  cases k with
  | complete =>
      cases k' <;> simp [resetKeyIdx] at hk
      exact ⟨rfl, (List.cons.inj (List.append_cancel_left h)).2⟩
  | dormant s =>
      cases k' <;> simp [resetKeyIdx] at hk
      rename_i s'
      dsimp only [resetKeyChars] at h
      simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
      obtain ⟨hs, h⟩ := name_sep hd h
      exact ⟨congrArg ResetKey.dormant hs, h⟩

end Tile.Construction.Family.OwnedSpellInjFields



end

-- source: Tile.Construction.Family.OwnedSpellInjNorth
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSpellInjNorth

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Family.OwnedSpellInjChars

open Tile.Construction.Family.OwnedSpellInjFree

open Tile.Construction.Family.OwnedSpellInjFields

theorem northKey_eq (g : NorthPort) : northKey (northPortChars g) = northIdx g := by
  cases g <;> rfl

/-- **The north-port spelling is injective.** -/
theorem north_inj {g g' : NorthPort} (h : northPortChars g = northPortChars g') : g = g' := by
  have hk := congrArg northKey h
  rw [northKey_eq, northKey_eq] at hk
  cases g with
  | lo p s n =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s' n'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, h⟩ := state_sep (by decide) h
      obtain ⟨hn, -⟩ := nat_sep (by decide) h
      subst hp hs hn
      rfl
  | ln p s n =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s' n'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, h⟩ := state_sep (by decide) h
      obtain ⟨hn, -⟩ := nat_sep (by decide) h
      obtain rfl : n = n' := Fin.ext hn
      subst hp hs
      rfl
  | bi p s =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, -⟩ := state_sep (by decide) h
      subst hp hs
      rfl
  | cp p s =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, -⟩ := state_sep (by decide) h
      subst hp hs
      rfl
  | branch p s b =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s' b'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, h⟩ := state_sep (by decide) h
      obtain ⟨hb, -⟩ := bool_sep h
      subst hp hs hb
      rfl
  | q p s b =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s' b'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, h⟩ := state_sep (by decide) h
      obtain ⟨hb, -⟩ := bool_sep h
      subst hp hs hb
      rfl
  | d p s b =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s' b'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, h⟩ := state_sep (by decide) h
      obtain ⟨hb, -⟩ := bool_sep h
      subst hp hs hb
      rfl
  | sa p s b =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s' b'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, h⟩ := state_sep (by decide) h
      obtain ⟨hb, -⟩ := bool_sep h
      subst hp hs hb
      rfl
  | store tr edge =>
      cases g' <;> simp [northIdx] at hk
      rename_i tr' edge'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨ht, h⟩ := transition_sep h
      obtain ⟨he, -⟩ := storeEdge_sep h
      subst ht he
      rfl
  | northPath tr edge =>
      cases g' <;> simp [northIdx] at hk
      rename_i tr' edge'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨ht, h⟩ := transition_sep h
      obtain ⟨he, -⟩ := nat_sep (by decide) h
      subst ht he
      rfl
  | evenJog tr edge =>
      cases g' <;> simp [northIdx] at hk
      rename_i tr' edge'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨ht, h⟩ := transition_sep h
      obtain ⟨he, -⟩ := nat_sep (by decide) h
      obtain rfl : edge = edge' := Fin.ext he
      subst ht
      rfl
  | evenDrop tr edge =>
      cases g' <;> simp [northIdx] at hk
      rename_i tr' edge'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨ht, h⟩ := transition_sep h
      obtain ⟨he, -⟩ := nat_sep (by decide) h
      obtain rfl : edge = edge' := Fin.ext he
      subst ht
      rfl
  | oddRepair tr edge =>
      cases g' <;> simp [northIdx] at hk
      rename_i tr' edge'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨ht, h⟩ := transition_sep h
      obtain ⟨he, -⟩ := nat_sep (by decide) h
      subst ht he
      rfl
  | returnPath tr edge =>
      cases g' <;> simp [northIdx] at hk
      rename_i tr' edge'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨ht, h⟩ := transition_sep h
      obtain ⟨he, -⟩ := nat_sep (by decide) h
      subst ht he
      rfl
  | bridge tr number outgoing =>
      cases g' <;> simp [northIdx] at hk
      rename_i tr' number' outgoing'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨ht, h⟩ := transition_sep h
      obtain ⟨hn, h⟩ := nat_sep (by decide) h
      have ho := dir_inj h
      obtain rfl : number = number' := Fin.ext hn
      subst ht ho
      rfl

end Tile.Construction.Family.OwnedSpellInjNorth



end

-- source: Tile.Construction.FrameZero.Seed
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Seed

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Exact source-role membership for Z10B support. -/
theorem mem_support_stock (t : PhysicalTile 3 String) :
    t ∈ legSupportFamily.stock ↔
      ∃ r ∈ Tile.Construction.Labels.LegSource.roles,
        keepSupport r = true ∧ Tile.Construction.Labels.LegSource.tile r = t := by
  rw [legSupportFamily, Tile.Construction.Family.Family.stock_ofList]
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨r, ⟨hr, hk⟩, ht⟩
    exact ⟨r, hr, hk, ht⟩
  · rintro ⟨r, hr, hk, ht⟩
    exact ⟨r, ⟨hr, hk⟩, ht⟩

/-- The source seed block is exactly the union of its four named roles. -/
theorem family_stock : family.stock =
    legSupportFamily.stock ∪ controllerFamily.stock ∪
      predecessorFamily.stock ∪ rootFamily.stock := by
  simp [family, Tile.Construction.Family.Family.stock_union]

theorem mem_predecessor_stock (t : PhysicalTile 3 String) :
    t ∈ predecessorFamily.stock ↔ t = predecessorTile := by
  rw [predecessorFamily, Tile.Construction.Family.Family.stock_ofList]
  simp

theorem mem_root_stock (t : PhysicalTile 3 String) :
    t ∈ rootFamily.stock ↔ t = rootTile := by
  rw [rootFamily, Tile.Construction.Family.Family.stock_ofList]
  simp

end Tile.Construction.FrameZero.Seed



end

-- source: Tile.Construction.FrameZero.Core
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Core

open Tile.Checker.FiniteSingletonTrace

/-- Physical union of the six source stocks, retaining their source order. -/
theorem core_stock : coreFamily.stock =
    Tile.Construction.Prefix.OddFamily.stringFamily.stock ∪
      (Tile.Construction.Prefix.WorkingReset.family.stock ∪
        (Tile.Construction.Prefix.Return.family.stock ∪
          (Tile.Construction.Prefix.SealLN.family.stock ∪
            (Tile.Construction.FrameZero.Probe.stationFamily.stock ∪
              Tile.Construction.FrameZero.Probe.resetFamily.stock)))) := by
  simp only [coreFamily, Tile.Construction.Family.Family.stock_union]

/-- Every core tile has provenance in one of the six source components. -/
theorem mem_core_stock (t : PhysicalTile 3 String) :
    t ∈ coreFamily.stock ↔
      t ∈ Tile.Construction.Prefix.OddFamily.stringFamily.stock ∨
      t ∈ Tile.Construction.Prefix.WorkingReset.family.stock ∨
      t ∈ Tile.Construction.Prefix.Return.family.stock ∨
      t ∈ Tile.Construction.Prefix.SealLN.family.stock ∨
      t ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock ∨
      t ∈ Tile.Construction.FrameZero.Probe.resetFamily.stock := by
  simp only [core_stock, Finset.mem_union]

end Tile.Construction.FrameZero.Core



end

-- source: Tile.Construction.FrameZero.DropFamily
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Drop

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.DropSource

/-- Exact whole-tile provenance from an occurrence list. -/
theorem mem_occurrence_stock (out : List TileAt) (t : PhysicalTile 3 String) :
    t ∈ (occurrenceFamily out).stock ↔ ∃ q, (q,t) ∈ out := by
  rw [Tile.Construction.Family.Family.mem_stock]
  change (∃ i : Fin out.length, (out[i]).2 = t) ↔ ∃ q, (q,t) ∈ out
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨(out[i]).1, ?_⟩
    have hm := List.getElem_mem i.isLt
    have hp : out[i] = ((out[i]).1,t) := Prod.ext rfl hi
    rw [← hp]
    exact hm
  · rintro ⟨q, hq⟩
    obtain ⟨i, hi, ht⟩ := List.getElem_of_mem hq
    exact ⟨⟨i,hi⟩, congrArg Prod.snd ht⟩

theorem mem_private_stock (t : PhysicalTile 3 String) :
    t ∈ privateFamily.stock ↔ ∃ q, (q,t) ∈ privateTiles := mem_occurrence_stock _ _

theorem family_stock : family.stock = oldFamily.stock ∪ privateFamily.stock :=
  Tile.Construction.Family.Family.stock_union _ _

end Tile.Construction.FrameZero.Drop



end

-- source: Tile.Construction.FrameZero.Base
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Z10BStructural

open Tile.Checker.FiniteSingletonTrace

/-- Physical stock of the source union, with the same right association as
the family constructor. This exposes component provenance to the catalog. -/
theorem base_stock : base.stock =
    Tile.Construction.FrameZero.Seed.family.stock ∪
      (Tile.Construction.FrameZero.Drop.family.stock ∪
          Tile.Construction.FrameZero.Core.coreFamily.stock) := by
  simp only [base, Tile.Construction.Family.Family.stock_union]

/-- A source-base tile comes from the seed, one of the DROP writers, or the
six-component core. This membership interface does not require disjointness. -/
theorem mem_base_stock (t : PhysicalTile 3 String) :
    t ∈ base.stock ↔
      t ∈ Tile.Construction.FrameZero.Seed.family.stock ∨
      t ∈ Tile.Construction.FrameZero.Drop.family.stock ∨
      t ∈ Tile.Construction.FrameZero.Core.coreFamily.stock := by
  simp only [base_stock, Finset.mem_union]

end Tile.Construction.FrameZero.Z10BStructural



end

-- source: Tile.Construction.FrameZero.ReaderDrop
section

set_option autoImplicit false

set_option linter.unnecessarySimpa false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.FrameZero.ReaderDrop

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.DropSource Tile.Construction.Prefix.State

open Tile.Construction.Prefix.Spelling Tile.Construction.Prefix.ReaderRoute

/-- The private source writer excludes any query distinct from its preserved
launch and its outer namespace. This only inverts the private label map. -/
theorem private_fibre_empty_of_disjoint (query : String) (e : Direction 3)
    (hlaunch : Tile.Construction.Labels.DRPString.portLabel ≠ query)
    (hprivate : ∀ g, "DRP7_Q6SER_PRIVATE:" ++ g ≠ query) :
    Tile.Construction.FrameZero.Drop.privateFamily.fibre e (some query) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs, hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
  obtain ⟨q, hq⟩ := (Tile.Construction.FrameZero.Drop.mem_private_stock t).mp hs
  obtain ⟨u, _, hu⟩ := List.mem_map.mp hq
  cases hu
  change (u.2 e).map (fun l => if l = Tile.Construction.Labels.DRPString.portLabel then l
    else "DRP7_Q6SER_PRIVATE:" ++ l) = some query at hf
  obtain ⟨g, _, hg⟩ := Option.map_eq_some_iff.mp hf
  split_ifs at hg with he
  · exact hlaunch (he ▸ hg)
  · exact hprivate g hg

end Tile.Construction.FrameZero.ReaderDrop



end

-- source: Tile.Construction.Prefix.PrefixeTypedProbe
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixeTypedProbe

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.PrefixeTypedOff

open Tile.Construction.Passes.Lift.SpellChars (nameChars)

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

/-- A face of a repaired tile is a face of the tile, or its `yp` face tagged `#side0`. -/
theorem repair_face (t : PhysicalTile 3 String) (d : Direction 3) (ℓ : String)
    (h : Tile.Construction.FrameZero.Probe.repair t d = some ℓ) :
    t d = some ℓ ∨ ∃ ℓ0, t Tile.Checker.TreeStock.yp = some ℓ0 ∧ ℓ = ℓ0 ++ "#side0" := by
  unfold Tile.Construction.FrameZero.Probe.repair at h
  split_ifs at h
  · simp only [Tile.Construction.Prefix.InventoryRepair.sideZeroFork] at h
    split_ifs at h
    · obtain ⟨ℓ0, h0, rfl⟩ := Option.map_eq_some_iff.mp h
      exact Or.inr ⟨ℓ0, h0, rfl⟩
    · exact Or.inl h
  · exact Or.inl h

/-- **The repaired PROBE station stock is outside the fine odd namespace.** -/
theorem station_off (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock) (d : Direction 3) (ℓ : String)
    (h : t d = some ℓ) : Off ℓ := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change Tile.Construction.FrameZero.Probe.repair
    (physicalSpell (Tile.Construction.Prefix.ProbeFamily.stationFamily.gen i)) d = some ℓ at h
  generalize Tile.Construction.Prefix.ProbeFamily.stationFamily.gen i = a at h
  rcases repair_face _ _ _ h with h' | ⟨ℓ0, h', rfl⟩
  · obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.mp h'
    exact probe_label_off l
  · obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.mp h'
    exact (probe_label_off l).append _

end Tile.Construction.Prefix.PrefixeTypedProbe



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

/-- Positive bond under all-positive strengths: equal, non-blank faces. -/
theorem pos_bond_iff {L : Type} [DecidableEq L] (G : GluePhysics L)
    (hG : ∀ l, 0 < G.strength l) (a b : GluePort L) :
    0 < G.bond a b ↔ a = b ∧ b.isSome := by
  rw [GluePhysics.bond_pos_iff]
  constructor
  · rintro ⟨l, rfl, rfl, -⟩
    simp
  · rintro ⟨rfl, h⟩
    obtain ⟨l, rfl⟩ := Option.isSome_iff_exists.mp h
    exact ⟨l, rfl, rfl, hG l⟩

end Generic

section Native

open Tile.Construction.Native.KeyParams (frameTile)

open Tile.Construction.Native.QT (rhoPow)

end Native

end

end Tile.Construction.Native.RotatedRef



end

-- source: Tile.Construction.Family.OwnedFrame
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFrame

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

section Step

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

theorem symbolStep_ne_head
    (words : Finset Word) (options : List Word) (p : Prefix words)
    (b : Bool) (output : Word → Word)
    (continueState : Prefix words → State) (finishState : Word → State)
    (hc : ∀ q, continueState q ≠ .head)
    (hf : ∀ w, finishState w ≠ .head) :
    (symbolStep words options p b output continueState finishState).2 ≠ .head := by
  cases hh : (options.filter (fun w => p.1 ++ [b] <+: w)).head? with
  | none =>
    simp [symbolStep, hh]
  | some w =>
    by_cases hp : p.1 ++ [b] ∈ prefixes words
    · simpa [symbolStep, hh, hp] using hc ⟨p.1 ++ [b], hp⟩
    · simpa [symbolStep, hh, hp] using hf w

/-- **`head` has no predecessor** under the typed Q6SER transition. -/
theorem step_ne_head (s : State) (b : Bool) : (step s b).2 ≠ .head := by
  cases s
  case head => cases b <;> simp [step]
  case bad => simp [step]
  case done => simp [step]
  all_goals
    simp only [step]
    apply symbolStep_ne_head
    · intro q
      simp
    · intro w
      (try dsimp only)
      (try split_ifs) <;> simp

end Step

section Frames

open Tile.Construction.Frames.Frozen

end Frames

end Tile.Construction.Family.OwnedFrame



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

theorem StemIn.append {P : List String} {ℓ : String} (h : StemIn P ℓ) (x : String) :
    StemIn P (ℓ ++ x) := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact ⟨p, hp, rest ++ x, String.append_assoc ..⟩

/-- A label with a stem separating from `H` is outside the namespace of `H`. -/
theorem not_headIn_of_stemIn {H P : List String} (hsep : ∀ p ∈ P, Sep p H) {ℓ : String}
    (h : StemIn P ℓ) : ¬ HeadIn H ℓ := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact not_headIn_of_sep (hsep p hp)

/-- `HeadIn` is preserved by appending (frame suffixes, side tags). -/
theorem HeadIn.append {H : List String} {ℓ : String} (h : HeadIn H ℓ) (x : String) :
    HeadIn H (ℓ ++ x) := by
  obtain ⟨p, hp, hpre⟩ := h
  exact ⟨p, hp, by rw [String.toList_append]; exact hpre.trans (List.prefix_append _ _)⟩

end Tile.Construction.Family.OwnedCore



end

-- source: Tile.Construction.Family.OwnedFamHeads
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamHeads

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedCore

/-- A label with a literal prefix `p ∈ P` has a stem of `P`. -/
theorem stemIn_of_prefix {p : String} {P : List String} {ℓ : String} (hp : p ∈ P)
    (h : p.toList <+: ℓ.toList) : StemIn P ℓ := by
  obtain ⟨t, ht⟩ := h
  refine ⟨p, hp, String.ofList t, ?_⟩
  calc ℓ = String.ofList ℓ.toList := (String.ofList_toList).symm
    _ = String.ofList (p.toList ++ t) := by rw [ht]
    _ = String.ofList p.toList ++ String.ofList t := String.ofList_append
    _ = p ++ String.ofList t := by rw [String.ofList_toList]

/-- A smaller head set has a smaller namespace. -/
theorem headIn_mono {H H' : List String} {ℓ : String} (h : HeadIn H ℓ) (hs : ∀ p ∈ H, p ∈ H') :
    HeadIn H' ℓ := by
  obtain ⟨p, hp, hpre⟩ := h
  exact ⟨p, hs p hp, hpre⟩

variable {La : Type} [DecidableEq La]

end Tile.Construction.Family.OwnedFamHeads



end

-- source: Tile.Construction.Family.OwnedFamOddHeads
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamOddHeads

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

/-- A closed label one of whose heads is found by evaluation. -/
theorem headIn_of_any {H : List String} {ℓ : String}
    (h : (H.any fun p => p.toList.isPrefixOf ℓ.toList) = true) : HeadIn H ℓ := by
  obtain ⟨p, hp, hpre⟩ := List.any_eq_true.mp h
  exact ⟨p, hp, List.isPrefixOf_iff_prefix.mp hpre⟩

end Tile.Construction.Family.OwnedFamOddHeads



end

-- source: Tile.Construction.Family.OwnedStation
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedStation

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.Guide (guidePiece guideTile)

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Tail

open Tile.Construction.Prefix.Backwrite (backwritePiece backwriteTile)

open Tile.Construction.Prefix.Station

open Tile.Construction.Family.OwnedFamOddHeads (NorthOdd)

theorem pure_tile2 {d1 d2 : Direction 3} {g1 g2 : NorthPort} (h1 : Tame g1) (h2 : Tame g2) :
    PureN (tile2 d1 (.north g1) d2 (.north g2)) := by
  intro e l h
  simp only [tile2] at h
  split_ifs at h
  · cases h; exact ⟨_, rfl, h1⟩
  · cases h; exact ⟨_, rfl, h2⟩

theorem mem_ite_nil {α : Type} {c : Prop} [Decidable c] {x : α} {L : List α}
    (h : x ∈ if c then L else []) : x ∈ L := by
  split_ifs at h
  · exact h
  · cases h

theorem raw_spec (s : State) (b : Bool) (role : Role) (e : Direction 3) (l : Label)
    (h : rawTile true s b role e = some l) :
    ∃ g, l = .north g ∧ NorthOdd g ∧ RdrPos s (readerPos b role) e g := by
  cases role <;> simp only [rawTile] at h <;> split_ifs at h <;> cases h <;>
    exact ⟨_, rfl, rfl, by simp [RdrPos, readerPos, *]⟩

theorem reader_spec (s : State) (b : Bool) (m : Position 3 × PhysicalTile 3 Label)
    (hm : m ∈ readerPiece true s b) (e : Direction 3) (l : Label) (h : m.2 e = some l) :
    (∃ g, l = .downDown (.north g) ∧ NorthOdd g) ∨
      ∃ g, l = .north g ∧ NorthOdd g ∧ RdrPos s m.1 e g := by
  obtain ⟨role, -, rfl⟩ := List.mem_map.mp hm
  replace h : readerTile true s b role e = some l := h
  simp only [readerTile, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
  split_ifs at h
  · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨g, rfl, hg, -⟩ := raw_spec s b role e x hx
    exact Or.inl ⟨g, rfl, hg⟩
  · exact Or.inr (raw_spec s b role e l h)

theorem rawStore_pure (s : State) (b : Bool) : ∀ m ∈ rawStorePiece true s b, PureN m.2 := by
  simp only [rawStorePiece, oddTerminal, startTile, startSecondTile, bridgeStartTile,
    northCornerTile, northRunTile, ↓reduceIte, List.forall_mem_append,
    List.forall_mem_cons, List.forall_mem_map, List.not_mem_nil, false_imp_iff, implies_true,
    and_true]
  repeat' apply And.intro
  all_goals first
    | exact pure_tile2 (by exact rfl) (by exact rfl)
    | (intro i _; exact pure_tile2 (by exact rfl) (by exact rfl))

theorem storeBridge_pure (s : State) (b : Bool) : PureN (storeBridge true s b).2 := by
  unfold storeBridge
  exact pure_tile2 (by exact rfl) (by exact rfl)

theorem shiftedStoreTile_pure (s : State) (b : Bool) (q : Position 3)
    {t : PhysicalTile 3 Label} (ht : PureN t) : PureN (shiftedStoreTile true s b q t) := by
  intro e l h
  simp only [shiftedStoreTile] at h
  split_ifs at h
  all_goals first
    | exact ht e l h
    | ((
          (cases h <;>
              exact ⟨_, rfl, by first
                | exact rfl
                | exact ⟨rfl, Tile.Construction.Family.OwnedFrame.step_ne_head _ _⟩⟩)))

theorem shiftedStore_pure (s : State) (b : Bool) :
    ∀ m ∈ shiftedStorePiece true s b, PureN m.2 := by
  intro m hm
  simp only [shiftedStorePiece, List.mem_flatMap] at hm
  obtain ⟨⟨q0, t0⟩, h0, hm⟩ := hm
  have ht0 : PureN t0 := rawStore_pure s b _ h0
  dsimp only at hm
  split_ifs at hm
  · rcases List.mem_cons.mp hm with rfl | hm
    · exact storeBridge_pure s b
    · rw [List.mem_singleton] at hm
      subst hm
      exact shiftedStoreTile_pure s b q0 ht0
  · rw [List.mem_singleton] at hm
    subst hm
    exact shiftedStoreTile_pure s b q0 ht0

theorem returnTile_pure (s : State) (b : Bool)
    (i : Fin (returnPoints true (step s b).1).length) : PureN (returnTile true s b i) := by
  intro e l h
  simp only [returnTile] at h
  split_ifs at h <;> ((
                         (cases h <;>
                             exact ⟨_, rfl, by first
                               | exact rfl
                               | exact ⟨rfl, Tile.Construction.Family.OwnedFrame.step_ne_head _ _⟩⟩)))

theorem shiftedReturnTile_pure (s : State) (b : Bool)
    (i : Fin (returnPoints true (step s b).1).length) :
    PureN (shiftedReturnTile true s b i) := by
  intro e l h
  simp only [shiftedReturnTile] at h
  split_ifs at h
  all_goals first
    | exact returnTile_pure s b i e l h
    | ((
          (cases h <;>
              exact ⟨_, rfl, by first
                | exact rfl
                | exact ⟨rfl, Tile.Construction.Family.OwnedFrame.step_ne_head _ _⟩⟩)))

theorem returnBridge_pure (s : State) (b : Bool) : PureN (returnBridge true s b).2 := by
  unfold returnBridge
  exact pure_tile2 (by exact rfl) (by exact rfl)

theorem shiftedReturn_pure (s : State) (b : Bool) :
    ∀ m ∈ shiftedReturnPiece true s b, PureN m.2 := by
  intro m hm
  simp only [shiftedReturnPiece, List.mem_flatMap] at hm
  obtain ⟨i, -, hm⟩ := hm
  split_ifs at hm
  · rcases List.mem_cons.mp hm with rfl | hm
    · exact shiftedReturnTile_pure s b i
    · rw [List.mem_singleton] at hm
      subst hm
      exact returnBridge_pure s b
  · rw [List.mem_singleton] at hm
    subst hm
    exact shiftedReturnTile_pure s b i

theorem loTail_pure (s : State) (b : Bool) : ∀ m ∈ shiftedLoTail true s b, PureN m.2 := by
  intro m hm
  obtain ⟨⟨q0, t0⟩, h0, rfl⟩ := List.mem_map.mp hm
  replace h0 : (q0, t0) ∈ oddLoTail true s b := h0
  rw [oddLoTail, List.mem_singleton] at h0
  cases h0
  exact pure_tile2 (by exact ⟨rfl, Tile.Construction.Family.OwnedFrame.step_ne_head s b⟩)
    (by exact ⟨rfl, Tile.Construction.Family.OwnedFrame.step_ne_head s b⟩)

end Tile.Construction.Family.OwnedStation



end

-- source: Tile.Construction.Family.OwnedBaseAtWalk
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedBaseAtWalk

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamOddHeads

/-- The character lists of `H` are the grammar heads. -/
theorem H_toList : H.map String.toList = Tile.Construction.Prefix.NorthStationHeads.oddHeadsL :=
  Tile.Construction.Prefix.NorthStationHeads.map_toList_ofList _

/-- Every stem of `P` is prefix-incomparable with every grammar head (closed literals). -/
theorem P_charSep : ∀ p ∈ P, ∀ c ∈ Tile.Construction.Prefix.NorthStationHeads.oddHeadsL,
    ¬ p.toList <+: c ∧ ¬ c <+: p.toList := by
  decide +kernel

/-- Every stem of `P` is prefix-incomparable with every head of `H`. -/
theorem P_sep : ∀ p ∈ P, Sep p H := fun p hp =>
  Tile.Construction.Prefix.NorthStationHeads.sep_of_charSep H_toList (P_charSep p hp)

/-- A closed label one of whose stems is found by evaluation. -/
theorem stemIn_of_any {Q : List String} {ℓ : String}
    (h : (Q.any fun p => p.toList.isPrefixOf ℓ.toList) = true) : StemIn Q ℓ := by
  obtain ⟨p, hp, hpre⟩ := List.any_eq_true.mp h
  exact stemIn_of_prefix hp (List.isPrefixOf_iff_prefix.mp hpre)

section Probe

open Tile.Construction.Prefix.State (bitsCode)

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Passes.Lift.SpellChars

end Probe

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

end Tile.Construction.Family.OwnedBaseAtWalk



end

-- source: Tile.Construction.Family.OwnedSplit
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSplit

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamOddHeads

open Tile.Construction.Family.OwnedStation

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

/-- `Hrest` is the grammar list `Tile.Construction.Prefix.NorthStationHeads.HrestL`: the one
comparison of the literal list with its grammar. -/
theorem Hrest_toList : Hrest.map String.toList =
    Tile.Construction.Prefix.NorthStationHeads.HrestL := by
  decide +kernel

/-- The spelling of the launch port begins with `loH`. -/
theorem lo_headIn (n : Nat) : HeadIn [loH] (labelSpell (.north (.lo true .head n))) := by
  unfold loH
  ((
      (dsimp only [labelSpell, northPortSpell, northBase, stateSpell, paritySpell,
          sourceName]
       simp only [Tile.Construction.Family.OwnedSplit.toString_zero, Tile.Construction.Family.OwnedSplit.toString_one, ↓reduceIte, ← String.append_assoc,
         String.reduceAppend]
       (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
           repeat (first
               | (exact headIn_of_any (by decide))
               | apply HeadIn.append))))))

/-- The spelling of the reader port `ln o head 0` begins with `ln0H`. -/
theorem ln0_headIn : HeadIn [ln0H] (labelSpell (.north (.ln true .head ⟨0, by decide⟩))) := by
  unfold ln0H
  ((
      (dsimp only [labelSpell, northPortSpell, northBase, stateSpell, paritySpell,
          sourceName]
       simp only [Tile.Construction.Family.OwnedSplit.toString_zero, Tile.Construction.Family.OwnedSplit.toString_one, ↓reduceIte, ← String.append_assoc,
         String.reduceAppend]
       (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
           repeat (first
               | (exact headIn_of_any (by decide))
               | apply HeadIn.append))))))

end Tile.Construction.Family.OwnedSplit



end

-- source: Tile.Construction.Family.OwnedFrameZero
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFrameZero

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro Side)

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.Owned

open Tile.Construction.Family.OwnedFrame

open Tile.Construction.Prefix.State (State)

open Tile.Construction.Prefix.PrefixStructuralReader (Label)

open Tile.Construction.Prefix.Spelling (labelSpell physicalSpell)

open Tile.Construction.Prefix.Station (stationPiece)

open Tile.Construction.Passes.Lift.TypedDriver (typedDriver)

open Tile.Construction.Model.ServiceInstallLayout (opp)

noncomputable section

/-- The fine heads are the grammar heads `Tile.Construction.Prefix.NorthStationHeads.oddHeadsL`: the
one comparison of the literal list with its grammar. -/
theorem oddHeads_toList : oddHeads.map String.toList =
    Tile.Construction.Prefix.NorthStationHeads.oddHeadsL := by
  decide +kernel

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

end

end Tile.Construction.Family.OwnedFrameZero



end

-- source: Tile.Construction.Family.OwnedSource
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSource

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro Side)

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.Owned

open Tile.Construction.Family.OwnedFrame

open Tile.Construction.Family.OwnedFrameZero

open Tile.Construction.Native.RotatedRef (FaceRel pos_bond_iff unitGlue)

open Tile.Construction.Passes.Choice (mapMoveR)

open Tile.Construction.Prefix.State (State)

open Tile.Construction.Prefix.Transition (hasTail isTrigger step)

open Tile.Construction.Prefix.PrefixStructuralReader (Label readerTile readerPos readerPiece)

open Tile.Construction.Prefix.Spelling (labelSpell physicalSpell)

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Prefix.Station (stationPiece forkTile nativePiece patchedGuidePiece)

open Tile.Construction.Prefix.Tail (markerPiece)

open Tile.Construction.Prefix.Backwrite (backwritePiece)

open Tile.Construction.Prefix.OddFamily (stationFamily stringFamily)

open Tile.Construction.Passes.Lift.TypedDriver (typedDriver)

open Tile.Construction.Model.ServiceInstallLayout (opp)

noncomputable section

section Generic

variable {La Lb : Type} [DecidableEq La] [DecidableEq Lb]

end Generic

theorem Sz_bond (a b : GluePort String) :
    0 < Sz.glue.interactionLaw.strength a b ↔ a = b ∧ b.isSome :=
  pos_bond_iff Tile.Construction.Platform.TileNumbering.glue (fun _ => Nat.one_pos) a b

theorem piece_eq (t : State × Bool × List Bool) : piece t = xsT t ++ [forkMove t] := rfl

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

end

end Tile.Construction.Family.OwnedSource



end

-- source: Tile.Construction.Family.OwnedPresent
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedPresent

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp zm)

open Tile.ATAM.R5Service (Macro Side)

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.Owned

open Tile.Construction.Family.OwnedFrame

open Tile.Construction.Family.OwnedFrameZero

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamOddHeads (headIn_of_any)

open Tile.Construction.Family.OwnedStation

open Tile.Construction.Family.OwnedSplit

open Tile.Construction.Prefix.State (State)

open Tile.Construction.Prefix.PrefixStructuralReader (Label)

open Tile.Construction.Prefix.Spelling (labelSpell physicalSpell)

open Tile.Construction.Prefix.Station (stationPiece)

open Tile.Construction.Passes.Lift.TypedDriver (typedDriver)

open Tile.Construction.Model.ServiceInstallLayout (opp)

/-- A head list each of whose heads extends a head of `H'` has the smaller namespace. -/
theorem headIn_of_cover {H H' : List String}
    (hc : ∀ h ∈ H, (H'.any fun p => p.toList.isPrefixOf h.toList) = true) {ℓ : String}
    (h : HeadIn H ℓ) : HeadIn H' ℓ := by
  obtain ⟨p, hp, hpre⟩ := h
  obtain ⟨q, hq, hqp⟩ := List.any_eq_true.mp (hc p hp)
  exact ⟨q, hq, (List.isPrefixOf_iff_prefix.mp hqp).trans hpre⟩

theorem cover_rest_oddL :
    ∀ c ∈ loH.toList :: ln0H.toList :: Tile.Construction.Prefix.NorthStationHeads.HrestL,
      (Tile.Construction.Prefix.NorthStationHeads.oddHeadsL.any fun q => q.isPrefixOf c) =
          true := by
  decide +kernel

theorem cover_rest_odd :
    ∀ h ∈ loH :: ln0H :: Hrest,
      (oddHeads.any fun p => p.toList.isPrefixOf h.toList) = true := by
  intro h hh
  have hm : (loH :: ln0H :: Hrest).map String.toList =
      loH.toList :: ln0H.toList :: Tile.Construction.Prefix.NorthStationHeads.HrestL := by
    rw [List.map_cons, List.map_cons, Hrest_toList]
  obtain ⟨q, hq, hpre⟩ :=
    List.any_eq_true.mp
        (cover_rest_oddL h.toList (Tile.Construction.Prefix.NorthStationHeads.mem_of_map hm hh))
  rw [← oddHeads_toList] at hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  exact List.any_eq_true.mpr ⟨p, hp, hpre⟩

/-- **`loH`, `ln0H`, `Hrest` refine `oddHeads`.** -/
theorem headIn_odd_of_rest {ℓ : String} (h : HeadIn (loH :: ln0H :: Hrest) ℓ) :
    HeadIn oddHeads ℓ :=
  headIn_of_cover cover_rest_odd h

theorem fineL_headIn_odd (l : Label) (h : FineL l) : HeadIn oddHeads (labelSpell l) := by
  apply headIn_odd_of_rest
  rcases fine_split l h with ⟨n, rfl⟩ | rfl | h3
  · exact headIn_mono (lo_headIn n) (fun p hp => by
      rcases List.mem_singleton.mp hp with rfl
      exact List.mem_cons_self)
  · exact headIn_mono ln0_headIn (fun p hp => by
      rcases List.mem_singleton.mp hp with rfl
      exact List.mem_cons_of_mem _ List.mem_cons_self)
  · exact headIn_mono h3 (fun p hp => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

end Tile.Construction.Family.OwnedPresent



end

-- source: Tile.Construction.Family.OwnedSpellInj
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSpellInj

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Family.OwnedSpellInjChars

open Tile.Construction.Family.OwnedSpellInjFree

open Tile.Construction.Family.OwnedSpellInjFields

open Tile.Construction.Family.OwnedSpellInjNorth

theorem guideKey_eq (p : Parity) (s : State) (port : GuidePort) :
    guideKey (guidePortChars p s port) = guideIdx port := by
  cases port <;> rfl

theorem guide_inj {p p' : Parity} {s s' : State} {port port' : GuidePort}
    (h : guidePortChars p s port = guidePortChars p' s' port') :
    p = p' ∧ s = s' ∧ port = port' := by
  have hk := congrArg guideKey h
  rw [guideKey_eq, guideKey_eq] at hk
  cases port with
  | entrance =>
      cases port' <;> simp [guideIdx] at hk
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hs, -⟩ := name_sep (by decide) h
      exact ⟨hp, hs, rfl⟩
  | edge i =>
      cases port' <;> simp [guideIdx] at hk
      rename_i i'
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hs, h⟩ := name_sep (by decide) h
      obtain ⟨hi, -⟩ := nat_sep (by decide) h
      exact ⟨hp, hs, congrArg GuidePort.edge (Fin.ext hi)⟩
  | fork =>
      cases port' <;> simp [guideIdx] at hk
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hs, -⟩ := name_sep (by decide) h
      exact ⟨hp, hs, rfl⟩

theorem labelKey_eq (l : Label) : labelKey (labelChars l) = labelIdx l := by
  cases l with
  | north g => cases g <;> rfl
  | guide p s port => cases port <;> rfl
  | _ => rfl

theorem labelIdx_of_eq {l l' : Label} (h : labelChars l = labelChars l') :
    labelIdx l = labelIdx l' := by
  have hk := congrArg labelKey h
  rwa [labelKey_eq, labelKey_eq] at hk

/-- **The character grammar of the station labels is injective.** -/
theorem labelChars_inj : ∀ l l' : Label, labelChars l = labelChars l' → l = l' := by
  intro l
  induction l with
  | north g =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i g'
      exact congrArg Label.north (north_inj (show northPortChars g = northPortChars g' from h))
  | downDown g ih =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i g'
      have h : ['z', '9', '-', 'd', 'o', 'w', 'n', '[', 'z', '9', '-', 'd', 'o', 'w', 'n', '['] ++ labelChars g ++ [']', ']'] =
          ['z', '9', '-', 'd', 'o', 'w', 'n', '[', 'z', '9', '-', 'd', 'o', 'w', 'n', '['] ++ labelChars g' ++ [']', ']'] := h
      exact congrArg Label.downDown
        (ih g' (List.append_cancel_left (List.append_cancel_right h)))
  | entryRoute  =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rfl
  | guide p s port =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i p' s' port'
      obtain ⟨hp, hs, hq⟩ := guide_inj
        (show guidePortChars p s port = guidePortChars p' s' port' from h)
      subst hp hs hq
      rfl
  | resetStart p key =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i p' key'
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hq, -⟩ := resetKey_sep (by decide) h
      subst hp hq
      rfl
  | doubleIn p s b =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i p' s' b'
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hs, h⟩ := name_sep (by decide) h
      obtain ⟨hb, -⟩ := bool_sep h
      subst hp hs hb
      rfl
  | doubleOut p s b =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i p' s' b'
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hs, h⟩ := name_sep (by decide) h
      obtain ⟨hb, -⟩ := bool_sep h
      subst hp hs hb
      rfl
  | doubleEdge p s b i =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i p' s' b' i'
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hs, h⟩ := name_sep (by decide) h
      obtain ⟨hb, h⟩ := bool_sep h
      obtain ⟨hi, -⟩ := nat_sep (by decide) h
      obtain rfl : i = i' := Fin.ext hi
      subst hp hs hb
      rfl
  | markIn p s =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i p' s'
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hs, -⟩ := name_sep (by decide) h
      subst hp hs
      rfl
  | markEdge p s i =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i p' s' i'
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hs, h⟩ := name_sep (by decide) h
      obtain ⟨hi, -⟩ := nat_sep (by decide) (List.cons.inj h).2
      subst hp hs hi
      rfl
  | backwriteIn  =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rfl
  | backwriteEdge i =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i i'
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hi, -⟩ := nat_sep (by decide) h
      exact congrArg Label.backwriteEdge (Fin.ext hi)
  | backwriteResume  =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rfl

/-- **The string spelling of the typed Q6SER station labels is injective.** -/
theorem labelSpell_injective : Function.Injective labelSpell := by
  intro l l' h
  have h2 := congrArg String.toList h
  rewrite [labelSpell_eq l, labelSpell_eq l', String.toList_ofList, String.toList_ofList] at h2
  exact labelChars_inj l l' h2

end Tile.Construction.Family.OwnedSpellInj



end

-- source: Tile.Construction.Prefix.StationRoute
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StationRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.StationSupport

open Tile.Construction.Family.OwnedSource (SL occAtG)

theorem route_split (s : State) (b : Bool) :
    route s b = Tile.Construction.Family.OwnedSource.xsT (s, b, []) ++
        [(pos 31 1 0, forkTile true s b)] := rfl

end Tile.Construction.Prefix.StationRoute



end

-- source: Tile.Construction.Prefix.PrefixeTypedOwned
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixeTypedOwned

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro Side)

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.Owned

open Tile.Construction.Family.OwnedFrameZero

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Prefix.PrefixeTypedOff

open Tile.Construction.Prefix.PrefixeTypedFamily

open Tile.Construction.Prefix.State (State)

/-- **The character head list is the earlier draft's `oddHeads`**: both are the grammar heads
`Tile.Construction.Prefix.NorthStationHeads.oddHeadsL`
(`Tile.Construction.Family.OwnedFrameZero.oddHeads_toList`). -/
theorem oddHeads_eq : oddHeads = oddHeadsC.map String.ofList :=
  Tile.Construction.Prefix.NorthStationHeads.eq_of_map_toList
      Tile.Construction.Family.OwnedFrameZero.oddHeads_toList
    (Tile.Construction.Prefix.NorthStationHeads.map_toList_ofList
        Tile.Construction.Prefix.NorthStationHeads.oddHeadsL)

/-- A label with no head of `oddHeadsC` is outside `HeadIn oddHeads`. -/
theorem not_headIn_of_clear {ℓ : String} (h : ∀ c ∈ oddHeadsC, ¬ c <+: ℓ.toList) :
    ¬ HeadIn oddHeads ℓ := by
  rintro ⟨p, hp, hpre⟩
  rw [oddHeads_eq] at hp
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
  rw [String.toList_ofList] at hpre
  exact h c hc hpre

variable {La : Type} [DecidableEq La]

end Tile.Construction.Prefix.PrefixeTypedOwned



end

-- source: Tile.Construction.Family.OwnedBaseRecv
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedBaseRecv

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.Owned (Sz)

open Tile.Construction.Family.OwnedFrameZero (oddHeads)

open Tile.Construction.Family.OwnedSource

open Tile.Construction.Family.OwnedBaseAtWalk

open Tile.Construction.Prefix.PrefixeTypedOff (Off)

open Tile.Construction.Prefix.State (State)

open Tile.Construction.Prefix.PrefixStructuralReader (Label)

open Tile.Construction.Prefix.Spelling (labelSpell physicalSpell)

open Tile.Construction.Prefix.Station (stationPiece)

noncomputable section

section NoRes

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.Guide (guidePiece guideTile)

open Tile.Construction.Prefix.Backwrite (backwritePiece backwriteTile)

open Tile.Construction.Family.OwnedStation (PureN reader_spec shiftedStore_pure shiftedReturn_pure loTail_pure mem_ite_nil)

theorem noRes_wrap (s : State) {t : PhysicalTile 3 Label} (ht : PureN t) :
    NoRes (wrapNative s t) := by
  intro e l h p k hl
  by_cases hT : hasTail s = true
  · rw [wrapNative, if_pos hT] at h
    obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.mp h
    cases hl
  · rw [wrapNative, if_neg hT] at h
    obtain ⟨g, rfl, -⟩ := ht e l h
    cases hl

theorem nativeStore_noRes (s : State) (b : Bool) (q : Position 3) {t : PhysicalTile 3 Label}
    (ht : PureN t) : NoRes (nativeStoreTile true s b q t) := by
  intro e l h
  simp only [nativeStoreTile] at h
  split_ifs at h
  all_goals first
    | exact noRes_wrap s ht e l h
    | (((cases h <;> (intro p k hc; cases hc))))

theorem doubleIncoming_noRes (s : State) (b : Bool) (i : Fin 30) (p : Parity) (k : ResetKey) :
    doubleIncoming true s b i ≠ .resetStart p k := by
  unfold doubleIncoming
  split_ifs <;> (intro hc; cases hc)

theorem doubleOutgoing_noRes (s : State) (b : Bool) (i : Fin 30) (p : Parity) (k : ResetKey) :
    doubleOutgoing true s b i ≠ .resetStart p k := by
  unfold doubleOutgoing
  split_ifs <;> (intro hc; cases hc)

theorem double_noRes (s : State) (b : Bool) : ∀ m ∈ doublePiece true s b, NoRes m.2 := by
  intro m hm e l h
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  replace h : doubleTile true s b i e = some l := h
  simp only [doubleTile] at h
  split_ifs at h
  · cases h; exact doubleIncoming_noRes s b i
  · cases h; exact doubleOutgoing_noRes s b i

theorem nativeReturn_noRes (s : State) (b : Bool) (q : Position 3) {t : PhysicalTile 3 Label}
    (ht : PureN t) : NoRes (nativeReturnTile true s b q t) := by
  intro e l h
  simp only [nativeReturnTile] at h
  split_ifs at h
  all_goals first
    | exact noRes_wrap s ht e l h
    | (((cases h <;> (intro p k hc; cases hc))))

theorem nativeLo_noRes (s : State) (b : Bool) (q : Position 3) {t : PhysicalTile 3 Label}
    (ht : PureN t) : NoRes (nativeLoTile true s b q t) := by
  intro e l h
  simp only [nativeLoTile] at h
  split_ifs at h
  all_goals first
    | exact noRes_wrap s ht e l h
    | (((cases h <;> (intro p k hc; cases hc))))

theorem marker_noRes (next : State) : ∀ m ∈ markerPiece true next, NoRes m.2 := by
  intro m hm e l h
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  replace h : markerTile true next i e = some l := h
  simp only [markerTile, markerIncoming, markerOutgoing] at h
  split_ifs at h <;> (((cases h <;> (intro p k hc; cases hc))))

theorem backwrite_noRes : ∀ m ∈ backwritePiece, NoRes m.2 := by
  intro m hm e l h
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  replace h : backwriteTile i e = some l := h
  simp only [backwriteTile, Tile.Construction.Prefix.Backwrite.incoming,
      Tile.Construction.Prefix.Backwrite.outgoing] at h
  split_ifs at h <;> (((cases h <;> (intro p k hc; cases hc))))

theorem guide_noRes (next : State) : ∀ m ∈ guidePiece true next, NoRes m.2 := by
  intro m hm e l h
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  replace h : guideTile true next i e = some l := h
  simp only [guideTile] at h
  split_ifs at h <;> (((cases h <;> (intro p k hc; cases hc))))

theorem firstGuide_noRes (s : State) (b : Bool) (q : Position 3) {t : PhysicalTile 3 Label}
    (ht : NoRes t) : NoRes (firstGuideTile true s b q t) := by
  intro e l h
  simp only [firstGuideTile] at h
  split_ifs at h
  all_goals first
    | exact ht e l h
    | (((cases h <;> (intro p k hc; cases hc))))

/-- **No station tile before the fork carries a `resetStart` label.** -/
theorem xsT_noRes (t : State × Bool × List Bool) : ∀ m ∈ xsT t, NoRes m.2 := by
  intro m hm
  simp only [xsT, nativePiece, List.mem_append] at hm
  rcases hm with (((((((h1 | h2) | h3) | h4) | h5) | hA) | hB) | hC)
  · intro e l h p k hl
    rcases reader_spec t.1 t.2.1 m h1 e l h with ⟨g, rfl, -⟩ | ⟨g, rfl, -, -⟩ <;> cases hl
  · obtain ⟨⟨q0, t0⟩, h0, rfl⟩ := List.mem_map.mp h2
    exact nativeStore_noRes t.1 t.2.1 q0 (shiftedStore_pure t.1 t.2.1 _ h0)
  · exact double_noRes t.1 t.2.1 m (mem_ite_nil h3)
  · obtain ⟨⟨q0, t0⟩, h0, rfl⟩ := List.mem_map.mp h4
    exact nativeReturn_noRes t.1 t.2.1 q0 (shiftedReturn_pure t.1 t.2.1 _ h0)
  · obtain ⟨⟨q0, t0⟩, h0, rfl⟩ := List.mem_map.mp h5
    exact nativeLo_noRes t.1 t.2.1 q0 (loTail_pure t.1 t.2.1 _ h0)
  · exact marker_noRes _ m (mem_ite_nil hA)
  · exact backwrite_noRes m (mem_ite_nil hB)
  · obtain ⟨⟨q0, t0⟩, h0, rfl⟩ := List.mem_map.mp hC
    exact firstGuide_noRes t.1 t.2.1 q0 (guide_noRes _ _ h0)

end NoRes

theorem spell_resetEntry :
    labelSpell (.resetStart true .complete) = Tile.Construction.Prefix.WorkingReset.resetEntry := by
  decide +kernel

theorem spell_portLabel : labelSpell (.north (.lo true .head 3)) =
    Tile.Construction.Labels.DRPString.portLabel := by
  decide +kernel

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

end

end Tile.Construction.Family.OwnedBaseRecv



end

-- source: Tile.Construction.Family.OwnedSourceClosed
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSourceClosed

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Family.OwnedSource.xsT

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.ATAM.R5Service (Macro Side)

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.Owned (Sz)

open Tile.Construction.Family.OwnedFrameZero (oddHeads)

open Tile.Construction.Family.OwnedSource

open Tile.Construction.Family.OwnedBaseRecv

open Tile.Construction.Family.OwnedBaseAtWalk

open Tile.Construction.Prefix.PrefixeTypedOff (Off)

open Tile.Construction.Prefix.State (State)

open Tile.Construction.Prefix.Transition (step)

open Tile.Construction.Prefix.PrefixStructuralReader (Label readerTile readerPos readerPiece)

open Tile.Construction.Prefix.Spelling (labelSpell physicalSpell)

open Tile.Construction.Prefix.Station (stationPiece forkTile nativePiece resetKey)

open Tile.Construction.Passes.Lift.TypedDriver (typedDriver luTile nextState)

open Tile.Construction.Passes.Choice (mapMoveR)

noncomputable section

theorem fkS_yp (t : State × Bool × List Bool) :
    fkS t yp = some (labelSpell (.resetStart true (resetKey (step t.1 t.2.1).2))) := rfl

theorem fork_ym (s : State) (b : Bool) : forkTile true s b ym = none := rfl

theorem mem_inc {x u : PhysicalTile 3 String} {e : Direction 3} :
    x ∈ incomingTiles Sz u e ↔
      x ∈ Tile.Construction.FrameZero.Z10BStructural.base.stock ∧ x e.opposite = u e ∧
          (u e).isSome := by
  rw [mem_incomingTiles, Sz_bond]
  exact Iff.rfl

theorem not_headIn_of_stem {ℓ : String} (h : StemIn P ℓ) : ¬ HeadIn oddHeads ℓ :=
  not_headIn_of_stemIn P_sep h

theorem not_headIn_of_off {ℓ : String} (h : Off ℓ) : ¬ HeadIn oddHeads ℓ :=
  Tile.Construction.Prefix.PrefixeTypedOwned.not_headIn_of_clear h.clear

/-- Every LEG label begins with a literal stem of `P`. -/
theorem leg_stem (l : Tile.Construction.Labels.LegSource.Label) :
    StemIn P (Tile.Construction.Labels.LegSource.spell l) := by
  cases l <;> (try (rename_i b; cases b)) <;> dsimp only
                                                  [Tile.Construction.Labels.LegSource.spell] <;>
    (open Tile.Construction.Labels.Inventory Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
        repeat (first
            | with_reducible apply StemIn.append
            | (exact stemIn_of_any (by decide)))))

theorem leg_cls (l : Tile.Construction.Labels.LegSource.Label) :
    Cls3 (Tile.Construction.Labels.LegSource.spell l) :=
  Or.inl (leg_stem l)

/-- The private root glue begins with a literal stem of `P`. -/
theorem root_stem : StemIn P Tile.Construction.FrameZero.Seed.privateRootGlue := by
  dsimp only [Tile.Construction.FrameZero.Seed.privateRootGlue]
  (open Tile.Construction.Labels.Inventory Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
      repeat (first
          | with_reducible apply StemIn.append
          | (exact stemIn_of_any (by decide)))))

theorem root_cls : Cls3 Tile.Construction.FrameZero.Seed.privateRootGlue := Or.inl root_stem

theorem seed_cls : ∀ τ ∈ Tile.Construction.FrameZero.Seed.family.stock, ∀ (e : Direction 3)
    (l : String),
    τ e = some l → Cls3 l := by
  intro τ ht e l hl
  have hleg (r : Tile.Construction.Labels.LegSource.Role)
      (h : Tile.Construction.Labels.LegSource.tile r e = some l) :
      Cls3 l := by
    obtain ⟨m, rfl⟩ := Tile.Construction.Labels.LegSource.tile_face r e _ h
    exact leg_cls m
  rw [Tile.Construction.FrameZero.Seed.family_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hc) | hp) | hr
  · obtain ⟨r, _, _, rfl⟩ := (Tile.Construction.FrameZero.Seed.mem_support_stock τ).mp hs
    exact hleg r hl
  · rw [Tile.Construction.FrameZero.Seed.controllerFamily,
      Tile.Construction.Family.Family.stock_ofList] at hc
    simp only [List.mem_toFinset, List.mem_map] at hc
    obtain ⟨r, _, rfl⟩ := hc
    exact hleg r hl
  · rw [Tile.Construction.FrameZero.Seed.mem_predecessor_stock] at hp
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Tile.Construction.FrameZero.Seed.predecessorTile,
          Tile.Construction.Family.FamiliesSmall.mk, xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact leg_cls .predecessor)
  · rw [Tile.Construction.FrameZero.Seed.mem_root_stock] at hr
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Tile.Construction.FrameZero.Seed.rootTile, Tile.Construction.Family.FamiliesSmall.mk,
          xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact root_cls)

section Drop

open Tile.Construction.Prefix.DropSource

theorem prefix_cls (g : String) : Cls3 (prefixLabel "DRP7" g) := by
  unfold prefixLabel
  split_ifs
  · ((
        first | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedSourceClosed Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.ATAM.R5Service Tile.Construction.Family.OwnedCore Tile.Construction.Family.Owned Tile.Construction.Family.OwnedFrameZero Tile.Construction.Family.OwnedSource Tile.Construction.Family.OwnedBaseRecv Tile.Construction.Family.OwnedBaseAtWalk Tile.Construction.Prefix.PrefixeTypedOff Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling Tile.Construction.Prefix.Station Tile.Construction.Passes.Lift.TypedDriver Tile.Construction.Passes.Choice in (
         (apply Or.inl; (try simp only [Bool.false_eq_true, ↓reduceIte,
             ← String.append_assoc, String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
                                                     repeat (first
                                                         | with_reducible apply StemIn.append
                                                         | (exact stemIn_of_any (by decide))))); done))) | exact Or.inr (Or.inr rfl)))
  · ((
        first | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedSourceClosed Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.ATAM.R5Service Tile.Construction.Family.OwnedCore Tile.Construction.Family.Owned Tile.Construction.Family.OwnedFrameZero Tile.Construction.Family.OwnedSource Tile.Construction.Family.OwnedBaseRecv Tile.Construction.Family.OwnedBaseAtWalk Tile.Construction.Prefix.PrefixeTypedOff Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling Tile.Construction.Prefix.Station Tile.Construction.Passes.Lift.TypedDriver Tile.Construction.Passes.Choice in (
         (apply Or.inl; (try simp only [Bool.false_eq_true, ↓reduceIte,
             ← String.append_assoc, String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
                                                     repeat (first
                                                         | with_reducible apply StemIn.append
                                                         | (exact stemIn_of_any (by decide))))); done))) | exact Or.inr (Or.inr rfl)))

/-- The DROP7 bridge labels begin with a literal stem of `P`. -/
theorem bridge_stem (g : String) (k : Nat) : StemIn P (bridgeLabel g k) := by
  dsimp only [bridgeLabel]
  (open Tile.Construction.Labels.Inventory Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
      repeat (first
          | with_reducible apply StemIn.append
          | (exact stemIn_of_any (by decide)))))

theorem bridge_cls (g : String) (k : Nat) : Cls3 (bridgeLabel g k) := Or.inl (bridge_stem g k)

/-- The old launch label begins with a literal stem of `P`. -/
theorem oldLaunch_stem : StemIn P (Tile.Construction.Labels.DRPString.oldLaunch false) := by
  simp only [Tile.Construction.Labels.DRPString.oldLaunch, Bool.false_eq_true, ↓reduceIte]
  (open Tile.Construction.Labels.Inventory Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
      repeat (first
          | with_reducible apply StemIn.append
          | (exact stemIn_of_any (by decide)))))

theorem oldLaunch_cls : Cls3 (Tile.Construction.Labels.DRPString.oldLaunch false) :=
    Or.inl oldLaunch_stem

/-- The private-prefixed labels begin with a literal stem of `P`. -/
theorem private_prefix_stem (g : String) : StemIn P ("DRP7_Q6SER_PRIVATE:" ++ g) := by
  (open Tile.Construction.Labels.Inventory Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
      repeat (first
          | with_reducible apply StemIn.append
          | (exact stemIn_of_any (by decide)))))

theorem private_prefix_cls (g : String) : Cls3 ("DRP7_Q6SER_PRIVATE:" ++ g) :=
  Or.inl (private_prefix_stem g)

theorem old_cls : ∀ τ ∈ Tile.Construction.FrameZero.Drop.oldFamily.stock, ∀ (e : Direction 3)
    (l : String),
    τ e = some l → Cls3 l := by
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Tile.Construction.FrameZero.Drop.oldFamily.fibre e (some l) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Tile.Construction.FrameZero.ReaderDrop.old_fibre_empty_of_disjoint l e
    (fun g hg => hn (hg ▸ prefix_cls g))
    (fun g k hg => hn (hg ▸ bridge_cls g k))
    (fun hg => hn (hg ▸ oldLaunch_cls))] at hm
  exact Finset.notMem_empty _ hm

theorem private_cls : ∀ τ ∈ Tile.Construction.FrameZero.Drop.privateFamily.stock,
    ∀ (e : Direction 3) (l : String), τ e = some l → Cls3 l := by
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Tile.Construction.FrameZero.Drop.privateFamily.fibre e (some l) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Tile.Construction.FrameZero.ReaderDrop.private_fibre_empty_of_disjoint l e
    (fun hg => hn (hg ▸ Or.inr (Or.inr rfl)))
    (fun g hg => hn (hg ▸ private_prefix_cls g))] at hm
  exact Finset.notMem_empty _ hm

theorem drop_cls : ∀ τ ∈ Tile.Construction.FrameZero.Drop.family.stock, ∀ (e : Direction 3)
    (l : String),
    τ e = some l → Cls3 l := by
  intro τ hτ e l hl
  rw [Tile.Construction.FrameZero.Drop.family_stock, Finset.mem_union] at hτ
  rcases hτ with h | h
  · exact old_cls τ h e l hl
  · exact private_cls τ h e l hl

end Drop

theorem reset_namespace_cls (l : String) :
    ClsW (Tile.Construction.Prefix.WorkingReset.namespaceReset l) := by
  dsimp only [Tile.Construction.Prefix.WorkingReset.namespaceReset]
  ((
      first | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedSourceClosed Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.ATAM.R5Service Tile.Construction.Family.OwnedCore Tile.Construction.Family.Owned Tile.Construction.Family.OwnedFrameZero Tile.Construction.Family.OwnedSource Tile.Construction.Family.OwnedBaseRecv Tile.Construction.Family.OwnedBaseAtWalk Tile.Construction.Prefix.PrefixeTypedOff Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling Tile.Construction.Prefix.Station Tile.Construction.Passes.Lift.TypedDriver Tile.Construction.Passes.Choice in (
       (apply Or.inl; (try simp only [Bool.false_eq_true, ↓reduceIte,
           ← String.append_assoc, String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
                                                   repeat (first
                                                       | with_reducible apply StemIn.append
                                                       | (exact stemIn_of_any (by decide))))); done))) | exact Or.inr rfl))

theorem reset_first_cls (a : Tile.Construction.Prefix.Stitch.ResetPhase) :
    ClsW (Tile.Construction.Prefix.WorkingReset.firstLabel a) := by
  cases a <;> dsimp only [Tile.Construction.Prefix.WorkingReset.firstLabel,
    Tile.Construction.Prefix.WorkingReset.namespaceReset] <;> ((
                                                                  first | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedSourceClosed Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.ATAM.R5Service Tile.Construction.Family.OwnedCore Tile.Construction.Family.Owned Tile.Construction.Family.OwnedFrameZero Tile.Construction.Family.OwnedSource Tile.Construction.Family.OwnedBaseRecv Tile.Construction.Family.OwnedBaseAtWalk Tile.Construction.Prefix.PrefixeTypedOff Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling Tile.Construction.Prefix.Station Tile.Construction.Passes.Lift.TypedDriver Tile.Construction.Passes.Choice in (
                                                                   (apply Or.inl; (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                       ← String.append_assoc, String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
                                                                                                               repeat (first
                                                                                                                   | with_reducible apply StemIn.append
                                                                                                                   | (exact stemIn_of_any (by decide))))); done))) | exact Or.inr rfl))

theorem reset_final_cls (a : Tile.Construction.Prefix.Stitch.ResetPhase) :
    ClsW (Tile.Construction.Prefix.WorkingReset.finalLabel a) := by
  cases a <;> dsimp only [Tile.Construction.Prefix.WorkingReset.finalLabel,
    Tile.Construction.Prefix.WorkingReset.returnEntry,
        Tile.Construction.Prefix.WorkingReset.namespaceReset] <;> ((
                                                                      first | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedSourceClosed Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.ATAM.R5Service Tile.Construction.Family.OwnedCore Tile.Construction.Family.Owned Tile.Construction.Family.OwnedFrameZero Tile.Construction.Family.OwnedSource Tile.Construction.Family.OwnedBaseRecv Tile.Construction.Family.OwnedBaseAtWalk Tile.Construction.Prefix.PrefixeTypedOff Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling Tile.Construction.Prefix.Station Tile.Construction.Passes.Lift.TypedDriver Tile.Construction.Passes.Choice in (
                                                                       (apply Or.inl; (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                           ← String.append_assoc, String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
                                                                                                                   repeat (first
                                                                                                                       | with_reducible apply StemIn.append
                                                                                                                       | (exact stemIn_of_any (by decide))))); done))) | exact Or.inr rfl))

theorem reset_edge_cls (a : Tile.Construction.Prefix.Stitch.ResetPhase) (k : Nat) :
    ClsW (Tile.Construction.Prefix.WorkingReset.edge a k) := by
  dsimp only [Tile.Construction.Prefix.WorkingReset.edge,
      Tile.Construction.Prefix.WorkingReset.namespaceReset]
  ((
      first | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedSourceClosed Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.ATAM.R5Service Tile.Construction.Family.OwnedCore Tile.Construction.Family.Owned Tile.Construction.Family.OwnedFrameZero Tile.Construction.Family.OwnedSource Tile.Construction.Family.OwnedBaseRecv Tile.Construction.Family.OwnedBaseAtWalk Tile.Construction.Prefix.PrefixeTypedOff Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling Tile.Construction.Prefix.Station Tile.Construction.Passes.Lift.TypedDriver Tile.Construction.Passes.Choice in (
       (apply Or.inl; (try simp only [Bool.false_eq_true, ↓reduceIte,
           ← String.append_assoc, String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
                                                   repeat (first
                                                       | with_reducible apply StemIn.append
                                                       | (exact stemIn_of_any (by decide))))); done))) | exact Or.inr rfl))

theorem reset_role_cls (r : Tile.Construction.Prefix.WorkingReset.ResetRole) (e : Direction 3)
    (l : String) (h : Tile.Construction.Prefix.WorkingReset.faces r e = some l) : ClsW l := by
  cases r with
  | inl pi =>
    obtain ⟨a, i⟩ := pi
    simp only [Tile.Construction.Prefix.WorkingReset.faces,
        Tile.Construction.Prefix.WorkingReset.resetTile] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_cls _
      | with_reducible exact reset_final_cls _
      | with_reducible exact reset_edge_cls _ _
  | inr b =>
    cases b <;>
      simp only [Tile.Construction.Prefix.WorkingReset.faces,
          Tile.Construction.Prefix.WorkingReset.resetFork,
        Bool.false_eq_true, ↓reduceIte] at h <;>
      split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_cls _
      | with_reducible exact reset_namespace_cls _

theorem reset_cls : ∀ τ ∈ Tile.Construction.Prefix.WorkingReset.family.stock,
    ∀ (e : Direction 3) (l : String), τ e = some l → ClsW l := by
  intro τ hτ e l h
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hτ
  obtain ⟨r, hr⟩ := Tile.Construction.Prefix.WorkingReset.recipe.gen_surjective i
  change Tile.Construction.Prefix.WorkingReset.recipe.gen i e = some l at h
  rw [← hr] at h
  exact reset_role_cls r e l h

/-- Every periodic or direct return port begins with a literal stem of `P`. -/
theorem return_port_stem (a : Tile.Construction.Prefix.Return.Port) :
    StemIn P (Tile.Construction.Prefix.Return.spell a) := by
  cases a <;> dsimp only [Tile.Construction.Prefix.Return.spell,
                  Tile.Construction.Prefix.Return.lab] <;>
    ((try simp only [String.reduceAppend]); (open Tile.Construction.Labels.Inventory Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
                                                repeat (first
                                                    | with_reducible apply StemIn.append
                                                    | (exact stemIn_of_any (by decide))))))

theorem return_port_cls (a : Tile.Construction.Prefix.Return.Port) :
    Cls3 (Tile.Construction.Prefix.Return.spell a) :=
  Or.inl (return_port_stem a)

theorem return_cls : ∀ τ ∈ Tile.Construction.Prefix.Return.family.stock,
    ∀ (e : Direction 3) (l : String), τ e = some l → Cls3 l := by
  intro τ hτ e l h
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hτ
  obtain ⟨r, hr⟩ := Tile.Construction.Prefix.Return.recipe.gen_surjective i
  change Tile.Construction.Prefix.Return.recipe.gen i e = some l at h
  rw [← hr] at h
  change (Tile.Construction.Prefix.Return.typedFaces r e).map
      Tile.Construction.Prefix.Return.spell = some l at h
  obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact return_port_cls m

theorem seal_face (r : Tile.Construction.Prefix.SealLN.Role) (e : Direction 3)
    (p : Tile.Construction.Prefix.SealLN.Port) (h : Tile.Construction.Prefix.SealLN.typedFaces r e =
        some p) :
    p ≠ .originalReset := by
  cases r with
  | cap i =>
    have hne : (Tile.Construction.Prefix.SealLN.capIndex i).val ≠ 0 := by
      simp [Tile.Construction.Prefix.SealLN.capIndex]
    simp only [Tile.Construction.Prefix.SealLN.typedFaces, Tile.Construction.Prefix.SealLN.capTile,
      Tile.Construction.Prefix.SealLN.serialTile, if_neg hne] at h
    split_ifs at h
    all_goals ((
                  (cases h <;> first
                      | done
                      | (intro hc; cases hc)
                      | (exfalso; simp [Tile.Construction.Prefix.SealLN.capIndex] at *))))
  | west i =>
    simp only [Tile.Construction.Prefix.SealLN.typedFaces,
        Tile.Construction.Prefix.SealLN.serialTile] at h
    split_ifs at h
    all_goals ((
                  (cases h <;> first
                      | done
                      | (intro hc; cases hc)
                      | (exfalso; simp [Tile.Construction.Prefix.SealLN.capIndex] at *))))
  | head i =>
    simp only [Tile.Construction.Prefix.SealLN.typedFaces,
        Tile.Construction.Prefix.SealLN.serialTile] at h
    split_ifs at h
    all_goals ((
                  (cases h <;> first
                      | done
                      | (intro hc; cases hc)
                      | (exfalso; simp [Tile.Construction.Prefix.SealLN.capIndex] at *))))
  | fork =>
    simp only [Tile.Construction.Prefix.SealLN.typedFaces, Tile.Construction.Prefix.SealLN.forkTile]
        at h
    split_ifs at h
    all_goals ((
                  (cases h <;> first
                      | done
                      | (intro hc; cases hc)
                      | (exfalso; simp [Tile.Construction.Prefix.SealLN.capIndex] at *))))

theorem seal_port_cls (p : Tile.Construction.Prefix.SealLN.Port) (hp : p ≠ .originalReset) :
    ClsS (Tile.Construction.Prefix.SealLN.spell p) := by
  cases p with
  | launch =>
    exact Or.inr (Tile.Construction.Prefix.PrefixeTypedProbe.probe_label_off
        (.north (.lo false .head 3)))
  | originalReset => exact absurd rfl hp
  | _ => dsimp only [Tile.Construction.Prefix.SealLN.spell,
      Tile.Construction.Prefix.SealLN.oddNamespace,
      Tile.Construction.Prefix.WorkingReset.returnExit]; ((
                                                             (apply Or.inl; (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                 ← String.append_assoc, String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
                                                                                                         repeat (first
                                                                                                             | with_reducible apply StemIn.append
                                                                                                             | (exact stemIn_of_any (by decide))))); done)))

theorem seal_cls : ∀ τ ∈ Tile.Construction.Prefix.SealLN.family.stock,
    ∀ (e : Direction 3) (l : String), τ e = some l → ClsS l := by
  intro τ hτ e l h
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hτ
  obtain ⟨r, hr⟩ := Tile.Construction.Prefix.SealLN.recipe.gen_surjective i
  change Tile.Construction.Prefix.SealLN.recipe.gen i e = some l at h
  rw [← hr] at h
  change (Tile.Construction.Prefix.SealLN.typedFaces r e).map
      Tile.Construction.Prefix.SealLN.spell = some l at h
  obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
  exact seal_port_cls m (seal_face r e m hm)

theorem headIn_resetEntry : HeadIn oddHeads Tile.Construction.Prefix.WorkingReset.resetEntry := by
  rw [← spell_resetEntry]
  exact Tile.Construction.Family.OwnedPresent.fineL_headIn_odd _ (Or.inl rfl)

theorem portLabel_ne_resetEntry : Tile.Construction.Labels.DRPString.portLabel ≠
    Tile.Construction.Prefix.WorkingReset.resetEntry := by
  rw [← spell_portLabel, ← spell_resetEntry]
  intro h
  cases Tile.Construction.Family.OwnedSpellInj.labelSpell_injective h

theorem reset_not_cls3 (h : Cls3 Tile.Construction.Prefix.WorkingReset.resetEntry) : False := by
  rcases h with h | h | h
  · exact not_headIn_of_stem h headIn_resetEntry
  · exact not_headIn_of_off h headIn_resetEntry
  · exact portLabel_ne_resetEntry h.symm

theorem reset_not_clsS (h : ClsS Tile.Construction.Prefix.WorkingReset.resetEntry) : False := by
  rcases h with h | h
  · exact not_headIn_of_stem h headIn_resetEntry
  · exact not_headIn_of_off h headIn_resetEntry

/-- **The receivers of the final fork's reset label are the working-reset head.** -/
theorem inc_yp (t : State × Bool × List Bool) (hdone : (step t.1 t.2.1).2 = .done) :
    incomingTiles Sz (fkS t) yp = {Tile.Construction.Prefix.WorkingReset.headTile} := by
  have hlab : fkS t yp = some Tile.Construction.Prefix.WorkingReset.resetEntry := by
    rw [fkS_yp, hdone, ← spell_resetEntry]
    rfl
  ext x
  rw [mem_inc, hlab, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, hxe, -⟩
    change x ym = some _ at hxe
    rw [Tile.Construction.FrameZero.Z10BStructural.mem_base_stock] at hx
    rcases hx with hseed | hdrop | hcore
    · exact (reset_not_cls3 (seed_cls x hseed _ _ hxe)).elim
    · exact (reset_not_cls3 (drop_cls x hdrop _ _ hxe)).elim
    · rw [Tile.Construction.FrameZero.Core.mem_core_stock] at hcore
      rcases hcore with hodd | hreset | hret | hseal | hps | hpr
      · exfalso
        obtain ⟨s', b', q, a, ha, rfl⟩ :=
          (Tile.Construction.Prefix.OddFamily.mem_stringFamily_stock_iff _).mp hodd
        rw [← spell_resetEntry] at hxe
        obtain ⟨l, hl, hls⟩ := Option.map_eq_some_iff.mp hxe
        have hl' : l = .resetStart true .complete :=
          Tile.Construction.Family.OwnedSpellInj.labelSpell_injective hls
        subst hl'
        have hmem : (q, a) ∈ piece (s', b', []) := ha
        rw [piece_eq] at hmem
        rcases List.mem_append.mp hmem with hm | hm
        · exact xsT_noRes (s', b', []) _ hm ym _ hl true .complete rfl
        · rw [List.mem_singleton] at hm
          cases hm
          change forkTile true s' b' ym = some _ at hl
          rw [fork_ym] at hl
          cases hl
      · have hf : x ∈ Tile.Construction.Prefix.WorkingReset.family.fibre
          Tile.Construction.Prefix.Return.ym
            (some Tile.Construction.Prefix.WorkingReset.resetEntry) :=
          Tile.Construction.Family.Family.mem_fibre.mpr ⟨hreset, hxe⟩
        rw [Tile.Construction.Prefix.WorkingReset.entry_fibre, Finset.mem_singleton] at hf
        exact hf
      · exact (reset_not_cls3 (return_cls x hret _ _ hxe)).elim
      · exact (reset_not_clsS (seal_cls x hseal _ _ hxe)).elim
      · exact (reset_not_clsS (Or.inr (Tile.Construction.Prefix.PrefixeTypedProbe.station_off x hps
          _ _ hxe))).elim
      · exact (reset_not_clsS (Or.inr (Tile.Construction.Prefix.PrefixeTypedProbe.reset_off x hpr _
          _ hxe))).elim
  · rintro rfl
    refine ⟨?_, Tile.Construction.Prefix.WorkingReset.head_receives, rfl⟩
    rw [Tile.Construction.FrameZero.Z10BStructural.mem_base_stock,
        Tile.Construction.FrameZero.Core.mem_core_stock]
    refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
    have h := Finset.mem_singleton_self Tile.Construction.Prefix.WorkingReset.headTile
    rw [← Tile.Construction.Prefix.WorkingReset.entry_fibre] at h
    exact (Tile.Construction.Family.Family.mem_fibre.mp h).1

end

end Tile.Construction.Family.OwnedSourceClosed



end

-- source: Tile.Construction.Prefix.StationContact
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StationContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.StationRoute

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositPrefixForeign

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  starInventory E N Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
  Tile.Construction.Passes.Delay.DepositRepairLabels.M
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

noncomputable section

theorem fork_mem_route (s : State) (b : Bool) :
    (pos 31 1 0, forkTile true s b) ∈ stationPiece true s b := by
  change _ ∈ route s b
  rw [route_split]
  exact List.mem_append_right _ (List.mem_singleton_self _)

theorem dormant_headIn (s : State) (b : Bool) :
    Tile.Construction.Family.OwnedCore.HeadIn Tile.Construction.Family.OwnedFrameZero.oddHeads
      (labelSpell (.resetStart true (resetKey (step s b).2))) := by
  have hmem := fork_mem_route s b
  exact Tile.Construction.Family.OwnedPresent.oddPresents s b _ _ hmem yp _ rfl

/-- The Z10B receivers of the fork's reset-start port: the working-reset head
when the successor is `done`, and nothing otherwise. -/
theorem base_yp_proof (s : State) (b : Bool) (y : PhysicalTile 3 String)
    (hy : y ∈ Tile.Construction.FrameZero.Z10BStructural.base.stock)
    (hf : y ym = some (labelSpell (.resetStart true (resetKey (step s b).2)))) :
    (step s b).2 = .done ∧ y = Tile.Construction.Prefix.WorkingReset.headTile := by
  by_cases hdone : (step s b).2 = .done
  · refine ⟨hdone, ?_⟩
    have hmem : y ∈ incomingTiles Tile.Construction.Family.Owned.Sz
        (Tile.Construction.Family.OwnedSourceClosed.fkS (tri s b)) yp :=
      Tile.Construction.Family.OwnedSourceClosed.mem_inc.mpr ⟨hy, hf, by rfl⟩
    rw [Tile.Construction.Family.OwnedSourceClosed.inc_yp (tri s b) hdone] at hmem
    exact Finset.mem_singleton.mp hmem
  · exfalso
    have hkey : resetKey (step s b).2 = .dormant (step s b).2 := by
      simp [resetKey, hdone]
    have hhead := dormant_headIn s b
    have hne : labelSpell (.resetStart true (resetKey (step s b).2)) ≠
        Tile.Construction.Prefix.WorkingReset.resetEntry := by
      rw [← Tile.Construction.Family.OwnedBaseRecv.spell_resetEntry, hkey]
      intro h
      cases Tile.Construction.Family.OwnedSpellInj.labelSpell_injective h
    have hport : labelSpell (.resetStart true (resetKey (step s b).2)) ≠
        Tile.Construction.Labels.DRPString.portLabel := by
      rw [← Tile.Construction.Family.OwnedBaseRecv.spell_portLabel]
      intro h
      cases Tile.Construction.Family.OwnedSpellInj.labelSpell_injective h
    have n3 : ¬ Tile.Construction.Family.OwnedSourceClosed.Cls3
        (labelSpell (.resetStart true (resetKey (step s b).2))) := by
      rintro (h | h | h)
      · exact Tile.Construction.Family.OwnedSourceClosed.not_headIn_of_stem h hhead
      · exact Tile.Construction.Family.OwnedSourceClosed.not_headIn_of_off h hhead
      · exact hport h
    have nW : ¬ Tile.Construction.Family.OwnedSourceClosed.ClsW
        (labelSpell (.resetStart true (resetKey (step s b).2))) := by
      rintro (h | h)
      · exact Tile.Construction.Family.OwnedSourceClosed.not_headIn_of_stem h hhead
      · exact hne h
    have nS : ¬ Tile.Construction.Family.OwnedSourceClosed.ClsS
        (labelSpell (.resetStart true (resetKey (step s b).2))) := by
      rintro (h | h)
      · exact Tile.Construction.Family.OwnedSourceClosed.not_headIn_of_stem h hhead
      · exact Tile.Construction.Family.OwnedSourceClosed.not_headIn_of_off h hhead
    rw [Tile.Construction.FrameZero.Z10BStructural.mem_base_stock] at hy
    rcases hy with hseed | hdrop | hcore
    · exact n3 (Tile.Construction.Family.OwnedSourceClosed.seed_cls y hseed _ _ hf)
    · exact n3 (Tile.Construction.Family.OwnedSourceClosed.drop_cls y hdrop _ _ hf)
    · rw [Tile.Construction.FrameZero.Core.mem_core_stock] at hcore
      rcases hcore with hodd | hreset | hret | hseal | hps | hpr
      · obtain ⟨s', b', q, a, ha, rfl⟩ :=
          (Tile.Construction.Prefix.OddFamily.mem_stringFamily_stock_iff _).mp hodd
        obtain ⟨l, hl, hls⟩ := Option.map_eq_some_iff.mp hf
        have hl' := Tile.Construction.Family.OwnedSpellInj.labelSpell_injective hls
        subst hl'
        have hmem : (q, a) ∈ Tile.Construction.Family.OwnedSource.piece (s', b', []) := ha
        rw [Tile.Construction.Family.OwnedSource.piece_eq] at hmem
        rcases List.mem_append.mp hmem with hm | hm
        · exact Tile.Construction.Family.OwnedBaseRecv.xsT_noRes (s', b', []) _ hm ym _ hl true _
            rfl
        · rw [List.mem_singleton] at hm
          cases hm
          change forkTile true s' b' ym = some _ at hl
          rw [Tile.Construction.Family.OwnedSourceClosed.fork_ym] at hl
          cases hl
      · exact nW (Tile.Construction.Family.OwnedSourceClosed.reset_cls y hreset _ _ hf)
      · exact n3 (Tile.Construction.Family.OwnedSourceClosed.return_cls y hret _ _ hf)
      · exact nS (Tile.Construction.Family.OwnedSourceClosed.seal_cls y hseal _ _ hf)
      · exact nS (Or.inr (Tile.Construction.Prefix.PrefixeTypedProbe.station_off y hps _ _ hf))
      · exact nS (Or.inr (Tile.Construction.Prefix.PrefixeTypedProbe.reset_off y hpr _ _ hf))

end

end Tile.Construction.Prefix.StationContact



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Prefix in
open Tile.Construction.Prefix.StationContact in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.Spelling in
open Tile.Construction.Prefix.Station in
open Tile.Construction.Family.OwnedFrame (turnJ) in
open Tile.Construction.Passes.Delay.Control in
theorem solution :
    ∀ (s : State) (b : Bool) (y : PhysicalTile 3 String)
    (hy : y ∈ Tile.Construction.FrameZero.Z10BStructural.base.stock)
    (hf : y ym = some (labelSpell (.resetStart true (resetKey (step s b).2)))),
    (step s b).2 = .done ∧ y = Tile.Construction.Prefix.WorkingReset.headTile :=
  @Tile.Construction.Prefix.StationContact.base_yp_proof
end
