-- Prove2me | Definitions.hex_1a.hex_62.Def_Tile_Construction_Native_SeedRaw_grp
-- name    : Tile_Construction_Native_SeedRaw_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T01:03:01.376628+00:00
-- url     : https://prove2.me/theorems/1a622581-54bb-4fb8-8487-7f95062dab8c
-- title:
--   Native.SeedRaw and 1 more modules
-- statement:
--   Definition layer of 2 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Native.SelectClassifierSourceWrite`, `Tile.Construction.Native.SeedRaw`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Native/SelectClassifierSourceWrite.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Native/SeedRaw.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_e7.hex_8f.Def_Tile_Construction_Seed_Seed_grp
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
import Mathlib.Data.String.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Std.Data.String.ToNat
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
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers

-- source: Tile.Construction.Native.SelectClassifierSourceWrite
section

set_option autoImplicit false

namespace Tile.Construction.Native.CommonSelectSourceDecoder

open Tile.ATAM

open Tile.Construction.Passes.Delay.SpellingFields

open Tile.Construction.Select.Select (zp)

def bitText (bp : Bool) : String := if bp then "1" else "0"

def stateSpell (p : Tile.Construction.Labels.SourceSpell.Parity) (s : StateName) : String :=
  p.text ++ ":k" ++ s.text

def wrap (d : Fin 4) (raw : String) : String :=
  Tile.Construction.Labels.SourceSpell.pfx ("BF" ++ toString d.val)
    (Tile.Construction.Labels.SourceSpell.rlab "north"
        [Tile.Construction.Labels.SourceSpell.lab "north17" ["base", raw]])

def storeLabel (d : Fin 4) (p : Tile.Construction.Labels.SourceSpell.Parity) (bp : Bool)
    (s t : StateName) : String :=
  wrap d (Tile.Construction.Labels.SourceSpell.lab "store"
    [p.text, stateSpell p s, "0", bitText bp, stateSpell p t,
      match p with | .e => "sa-sb" | .o => "sa-sa2"])

/-- Decimal state names and the four source headers contain no commas. -/
theorem StateName.comma_free (s : StateName) : ',' ∉ s.text.toList := by
  cases s with
  | q n =>
    simpa [StateName.text, String.toList_append] using
      nat_separator_absent n ',' (by decide)
  | sel | al | pa | out => decide

theorem parity_comma_free (p : Tile.Construction.Labels.SourceSpell.Parity) : ',' ∉
    p.text.toList := by
  cases p <;> decide

theorem state_comma_free (p : Tile.Construction.Labels.SourceSpell.Parity) (s : StateName) :
    ',' ∉ (stateSpell p s).toList := by
  cases p <;> simp [stateSpell, Tile.Construction.Labels.SourceSpell.Parity.text,
      String.toList_append, s.comma_free]

/-- The source wrappers contribute only their fixed punctuation and side. -/
theorem wrap_eq (d : Fin 4) (raw : String) :
    wrap d raw = "c43-r1-BF" ++ toString d.val ++ ":north[north17[base," ++ raw ++ "]]" := by
  apply String.toList_injective
  simp [wrap, Tile.Construction.Labels.SourceSpell.pfx, Tile.Construction.Labels.SourceSpell.rlab,
      Tile.Construction.Labels.SourceSpell.lab,
    String.startsWith_string_iff, String.toList_append, List.append_assoc]

/-- Recover the written field without identifying either state or parity. -/
theorem storeLabel_bit_unique (d : Fin 4) (p p' : Tile.Construction.Labels.SourceSpell.Parity)
    (bp bp' : Bool) (s t s' t' : StateName)
    (h : storeLabel d p bp s t = storeLabel d p' bp' s' t') : bp = bp' := by
  simp only [storeLabel, wrap_eq, Tile.Construction.Labels.SourceSpell.lab] at h
  simp only [String.intercalate_cons_cons, String.intercalate_singleton,
    String.append_assoc, String.append_right_inj] at h
  obtain ⟨_, hs⟩ := string_separator_inj ',' _ _ _ _
    (parity_comma_free p) (parity_comma_free p')
    (by simpa only [show String.singleton ',' = "," from rfl, String.append_assoc] using h)
  obtain ⟨_, hb⟩ := string_separator_inj ',' _ _ _ _
    (state_comma_free p s) (state_comma_free p' s')
    (by simpa only [show String.singleton ',' = "," from rfl, String.append_assoc] using hs)
  have hn (b : Bool) : ',' ∉ (bitText b).toList := by cases b <;> decide
  obtain ⟨hw, _⟩ := string_separator_inj ',' _ _ _ _ (hn bp) (hn bp')
    (by simpa only [show String.singleton ',' = "," from rfl, String.append_assoc,
            String.append_right_inj] using hb)
  cases bp <;> cases bp' <;> simp_all [bitText]

/-- The actual source store label is present on the physical upward face. -/
def SourceWrite (d : Fin 4) (bp : Bool) (τ : TileType 3 (GluePort String)) : Prop :=
  ∃ (p : Tile.Construction.Labels.SourceSpell.Parity) (s t : StateName),
    τ zp = some (Tile.Construction.Frames.Frozen.label
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex d) (storeLabel d p bp s t))

/-- Take and pass are distinct source write columns at every station index. -/
def IsTake (d : Fin 4) (_k : Nat) (τ : TileType 3 (GluePort String)) : Prop :=
  SourceWrite d true τ

def IsPass (d : Fin 4) (_k : Nat) (τ : TileType 3 (GluePort String)) : Prop :=
  SourceWrite d false τ

/-- A single upward face cannot carry both source written-bit columns. -/
theorem sourceWrite_not_both (d : Fin 4) (τ : TileType 3 (GluePort String)) :
    SourceWrite d true τ → ¬ SourceWrite d false τ := by
  rintro ⟨p,s,t,ht⟩ ⟨p',s',t',hp⟩
  have h := Tile.Construction.Frames.Frozen.label_injective
      (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex d)
    (Option.some.inj (ht.symm.trans hp))
  exact Bool.false_ne_true (storeLabel_bit_unique d p p' true false s t s' t' h).symm

/-- Direct decoder-table take/pass exclusion, uniform in the geometric index. -/
theorem take_not_pass (d : Fin 4) (k : Nat) (τ : TileType 3 (GluePort String)) :
    IsTake d k τ → ¬ IsPass d k τ := sourceWrite_not_both d τ

end Tile.Construction.Native.CommonSelectSourceDecoder



end

-- source: Tile.Construction.Native.SeedRaw
section

set_option autoImplicit false

namespace Tile.Construction.Native.SeedRaw

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSeed

open Tile.Construction.Seed.Columns (Entry seedManifest cellPos colCell colTemplate)

open Tile.Construction.Seed.MacroSeedGlue (moveCell movedM move mapTile)

open Tile.Construction.Seed.MacroSeedCensus (rho laneX laneY)

open Tile.Construction.Seed.MacroSeedLane (resOrigin)

open Tile.Construction.Seed.MacroSeedProgram (seedRelM posCode centreRel)

open Tile.Construction.Seed.MacroSeedDecode (placeR5)

open Tile.Construction.Seed.MacroSeedBranch (branchTemplates)

open Tile.Construction.Seed.MacroSeedValid

attribute [local irreducible] Tile.Construction.Model.Scale.widths
    Tile.Construction.Model.Scale.pitch Tile.Construction.Platform.Platform.tileIndex

/-- A signed triple as a position. -/
def toPos (t : ℤ × ℤ × ℤ) : Position 3 := ![t.1, t.2.1, t.2.2]

/-- The centre component: `SEEDC` at `(0,0,-14)` and the trunk with its hub. -/
def centreK (mask : Fin 4 → Bool) : List ((ℤ × ℤ × ℤ) × Entry) :=
  ((0, 0, -14), seedcE) ::
    (List.range 18).map fun j : ℕ => ((0, 0, -15 - (j : ℤ)), trunkT mask j)

/-- The side-`S` lane. -/
def laneK (n : ℕ) : List ((ℤ × ℤ × ℤ) × Entry) :=
  (List.range (laneY n).toNat).map (fun j : ℕ => ((0, (j : ℤ) + 1, -32), northT n j)) ++
    (List.range (-laneX n).toNat).map
      (fun j : ℕ => ((-((j : ℤ) + 1), laneY n, -32), westT n j)) ++
      (List.range 38).map (fun j : ℕ => ((laneX n, laneY n, -31 + (j : ℤ)), riserE))

/-- The residue origin as a triple. -/
def resOriginT (n : ℕ) : ℤ × ℤ × ℤ :=
  (-(32 * (Tile.Construction.Model.Scale.wordLengthR5 n : ℤ) + 17),
      Tile.Construction.Model.Repr.halfScale n + 97, 0)

/-- The side-`S` residue branch of word `w`. -/
def resK (n : ℕ) (w : List Bool) : List ((ℤ × ℤ × ℤ) × Entry) :=
  (List.range w.length).flatMap fun i =>
    (colTemplate branchTemplates w i).map fun e =>
      (((resOriginT n).1 + (32 * (i : ℤ) + e.x), (resOriginT n).2.1 + e.y,
        (resOriginT n).2.2 + e.z), e)

/-- One side-`S` piece. -/
def pieceK (n : ℕ) (w : List Bool) : List ((ℤ × ℤ × ℤ) × Entry) := laneK n ++ resK n w

/-- **The keyed relative manifest**: centre (side `0`) and each active side `k`. -/
def keyedRel (n : ℕ) (mask : Fin 4 → Bool) (words : Fin 4 → List Bool) :
    List ((ℤ × ℤ × ℤ) × Fin 4 × Entry) :=
  (centreK mask).map (fun c => (c.1, 0, c.2)) ++
    (List.finRange 4).flatMap fun k =>
      if mask k then (pieceK n (words k)).map (fun c => (c.1, k, c.2)) else []

/-- The physical tile of a keyed cell. -/
def keyTile (k : Fin 4) (e : Entry) : PhysicalTile 3 String :=
  mapTile (Tile.Construction.Seed.Inventory.runtimeLabel ∘ sideLabel k) (rotateTile (qt k) e.tile)

/-- The quarter turn `rho k` on triples. -/
def rhoT (k : Fin 4) (t : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  match k with
  | 0 => (t.1, t.2.1, t.2.2)
  | 1 => (-t.2.1, t.1, t.2.2)
  | 2 => (-t.1, -t.2.1, t.2.2)
  | 3 => (t.2.1, -t.1, t.2.2)

/-- The placement `placeR5` on triples, from the block origin `(a, b)`. -/
def placeT (n : ℕ) (a b : ℤ) (t : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  ((Tile.Construction.Model.Scale.scaleR5 n : ℤ) * a +
      (Tile.Construction.Model.Repr.halfScale n + t.1),
    (Tile.Construction.Model.Scale.scaleR5 n : ℤ) * b +
        (Tile.Construction.Model.Repr.halfScale n + t.2.1),
    (Tile.Construction.Model.Scale.scaleR5 n : ℤ) * 0 +
        (Tile.Construction.Model.Repr.halfScale n + t.2.2))

/-- The platform id of a keyed cell. -/
noncomputable def idFun (k : Fin 4) (e : Entry) : ℕ :=
  tidOf Tile.Construction.Platform.Platform.tileIndex (some (keyTile k e))

/-- The keyed cell as a runtime placement. -/
noncomputable def placement (n : ℕ) (a b : ℤ) (c : (ℤ × ℤ × ℤ) × Fin 4 × Entry) :
    SeedPlacementCode :=
  ⟨[(placeT n a b (rhoT c.2.1 c.1)).1, (placeT n a b (rhoT c.2.1 c.1)).2.1,
    (placeT n a b (rhoT c.2.1 c.1)).2.2], idFun c.2.1 c.2.2⟩

/-- Every template entry the construction can use. -/
noncomputable def allEntries : List Entry :=
  [seedcE, trunkE, northE, turnE, westE, cornerE, riserE] ++
    (Finset.univ : Finset (Fin 4 → Bool)).toList.map hubE ++
      ([false, true].flatMap fun b => [false, true].flatMap fun f =>
        [false, true].flatMap fun l => branchTemplates b f l)

/-- The id of a keyed cell, read from the fixed list of entries. -/
noncomputable def idLookup (k : Fin 4) (e : Entry) : ℕ :=
  (allEntries.map (idFun k)).getD (allEntries.idxOf e) 0

/-- The placement with looked-up ids. -/
noncomputable def placementL (n : ℕ) (a b : ℤ) (c : (ℤ × ℤ × ℤ) × Fin 4 × Entry) :
    SeedPlacementCode :=
  ⟨[(placeT n a b (rhoT c.2.1 c.1)).1, (placeT n a b (rhoT c.2.1 c.1)).2.1,
    (placeT n a b (rhoT c.2.1 c.1)).2.2], idLookup c.2.1 c.2.2⟩

open Tile.Construction.Seed.WordsPrimrec

/-- The first seed entry's coordinates. -/
def headCoords (code : CanonicalTargetCode 2) : List ℤ := (code.seed.headD (⟨[]⟩, 0)).1.coords

/-- **The native seed list, from the code alone.** -/
noncomputable def nativeSeedRaw (code : CanonicalTargetCode 2) : List SeedPlacementCode :=
  (keyedRel code.tiles.length (fun k => maskRaw code k) (fun k => wordsRaw code k)).map
    (placementL code.tiles.length ((headCoords code).getD 0 0) ((headCoords code).getD 1 0))

end Tile.Construction.Native.SeedRaw



end


