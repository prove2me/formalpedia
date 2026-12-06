-- Prove2me | Definitions.hex_6f.hex_94.Def_Tile_Construction_Passes_Delay_DepositRepairStock
-- name    : Tile_Construction_Passes_Delay_DepositRepairStock
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T00:36:27.536187+00:00
-- url     : https://prove2.me/theorems/6f940955-c0ae-496e-992d-e018fb964726
-- title:
--   Tile.Construction.Passes.Delay.DepositRepairStock
-- statement:
--   The global physical replacement of the deposit prefix. Old families.
--
--   Definition layer of module `Tile.Construction.Passes.Delay.DepositRepairStock` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/DepositRepairStock.lean

import Definitions.hex_bb.hex_15.Def_Tile_Construction_Passes_Delay_DepositRepairLabels
import Aesop.Search.Queue
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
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
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.BasicAux
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.List.Sublist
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
import Init.Data.Zero
import Init.GetElem
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.Prelude
import Init.PropLemmas
import Init.SizeOf
import Init.System.IO
import Init.Util
import Init.WF
import Lean.Elab.DocString.Builtin
import Mathlib
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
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
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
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
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Defs
import Mathlib.Data.List.GetD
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
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.SProd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.Logic.Relation
import Mathlib.Order.Basic
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.PropInstances
import Mathlib.Order.RelIso.Basic
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Antilipschitz
import Std.Data.String.ToNat
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Fan.StructuralGuide (Pt toward polyline axisSegment)

open Tile.Construction.Passes.Delay.PrefixGeometry (polyline_cleanCorners)

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

/-- Every parameter is an actual deposit key of a valid source control. -/
abbrev Params := Mode × Parity × Tile.Construction.Passes.Delay.DepositRepairGeometry.DepositState

def key (a : Params) : DKey := keyOf a.2.2.val

theorem key_deposit (a : Params) : ∃ ph bit first final,
    key a = .deposit ph bit first final := a.2.2.property

def oldPoints (a : Params) : List Pt :=
  Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints 31 0 (key a)

def newPoints (a : Params) : List Pt :=
  match key a with
  | .deposit ph bit first final => Tile.Construction.Passes.Delay.DepositRepairGeometry.points ph
                                      bit first final
  | _ => []

def fields (a : Params) (n : Nat) : Tile.Construction.Passes.Delay.DepositRepairLabels.Fields :=
  match key a with
  | .deposit ph bit first final => ⟨a.1,a.2.1,ph,bit,first,final,n⟩
  | _ => ⟨a.1,a.2.1,0,false,false,false,n⟩

def freshTag (a : Params) (n : Nat) : String × Fin 4 :=
  (Tile.Construction.Passes.Delay.DepositRepairLabels.freshBase (fields a n),0)

/-- The installed normalized direction and label action, followed once by
the physical String renderer. -/
def renderTile (j : Fin 4) (t : PhysicalTile 3 (String × Fin 4)) :
    PhysicalTile 3 String :=
  GlueLift.liftTile Tile.Construction.Family.F0DelayTagged.render
      ((Tile.Construction.Family.FrameAction.standard String).rotateTile j t)

def oldTile (a : Params) (j : Fin 4) (i : Fin (oldPoints a).length) :
    PhysicalTile 3 String :=
  renderTile j (GlueLift.liftTile Tile.Construction.Family.F0DelayTagged.taggedSpell
    (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixTile a.1 a.2.1 (key a) 31 0 i))

/-- The source serial rule generalized to the normalized old/fresh alphabet. -/
def serialPort {α : Type} (inputFace : Direction 3) (input : α)
    (output : Option (Direction 3 × α)) : PhysicalTile 3 α :=
  fun e => if e = inputFace then some input else
    match output with
    | none => none
    | some (d,g) => if e = d then some g else none

def newInputFace (a : Params) (i : Fin (newPoints a).length) : Direction 3 :=
  toward (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point (newPoints a) i)
    (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior (newPoints a)
        Tile.Construction.Passes.Delay.DepositRepairGeometry.producer i)

def newInput (a : Params) (i : Fin (newPoints a).length) : String × Fin 4 :=
  if i.val = 0 then Tile.Construction.Family.F0DelayTagged.taggedSpell
                      (.resetStart a.1 a.2.1 (.live (key a)))
  else freshTag a (i.val-1)

def newOutput (a : Params) (i : Fin (newPoints a).length) :
    Option (Direction 3 × (String × Fin 4)) :=
  if h : i.val+1 < (newPoints a).length then
    some (toward (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point (newPoints a) i)
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point (newPoints a) ⟨i.val+1,h⟩),
          freshTag a i.val)
  else (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a)).map
    (fun dg => (dg.1,Tile.Construction.Family.F0DelayTagged.taggedSpell dg.2))

def newTaggedTile (a : Params) (i : Fin (newPoints a).length) :
    PhysicalTile 3 (String × Fin 4) := serialPort (newInputFace a i) (newInput a i) (newOutput a i)

def newTile (a : Params) (j : Fin 4) (i : Fin (newPoints a).length) :
    PhysicalTile 3 String := renderTile j (newTaggedTile a i)

abbrev OldIndex := Σ a : Params, Fin 4 × Fin (oldPoints a).length

abbrev NewIndex := Σ a : Params, Fin 4 × Fin (newPoints a).length

noncomputable def oldFamily : Tile.Construction.Family.Family String where
  Index := OldIndex
  gen i := oldTile i.1 i.2.1 i.2.2

noncomputable def newFamily : Tile.Construction.Family.Family String where
  Index := NewIndex
  gen i := newTile i.1 i.2.1 i.2.2

noncomputable def E : Finset (PhysicalTile 3 String) := oldFamily.stock

noncomputable def N : Finset (PhysicalTile 3 String) := newFamily.stock

attribute [local irreducible] E N

/-- Keep each old generator exactly when its complete physical function
is outside E, in every old family. -/
noncomputable def retainedFamily
    (f : Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.Fam) :
    Tile.Construction.Family.Family String :=
  (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.family f).restrict
    (fun i => (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.family f).gen i ∉ E)

noncomputable def starInventory : Tile.Construction.Family.Inventory String where
  Fam := Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.Fam ⊕ Unit
  family
    | .inl f => retainedFamily f
    | .inr _ => newFamily

attribute [local irreducible] starInventory

theorem mem_N_iff (t : PhysicalTile 3 String) :
    t ∈ N ↔ ∃ a j i, newTile a j i = t := by
  rw [N,Tile.Construction.Family.Family.mem_stock]
  constructor
  · rintro ⟨⟨a,j,i⟩,h⟩
    exact ⟨a,j,i,h⟩
  · rintro ⟨a,j,i,h⟩
    exact ⟨⟨a,j,i⟩,h⟩

theorem mem_star_iff (t : PhysicalTile 3 String) :
    t ∈ starInventory.stock ↔
        (t ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock ∧ t ∉ E) ∨ t ∈ N := by
  rw [starInventory,Tile.Construction.Family.Inventory.mem_stock]
  constructor
  · rintro ⟨f,hf⟩
    cases f with
    | inl f =>
      obtain ⟨i,hi,he⟩ := Tile.Construction.Family.Family.mem_stock_restrict.mp hf
      exact Or.inl ⟨Tile.Construction.Family.Inventory.mem_stock.mpr
          ⟨f,Tile.Construction.Family.Family.mem_stock.mpr ⟨i,he⟩⟩,he ▸ hi⟩
    | inr u =>
      apply Or.inr
      rw [N]
      exact hf
  · rintro (⟨ht,he⟩ | hn)
    · obtain ⟨f,hf⟩ := Tile.Construction.Family.Inventory.mem_stock.mp ht
      obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hf
      exact ⟨.inl f,Tile.Construction.Family.Family.mem_stock_restrict.mpr ⟨i,he,rfl⟩⟩
    · refine ⟨.inr (),?_⟩
      rw [N] at hn
      exact hn

theorem new_mem_star (a : Params) (j : Fin 4) (i : Fin (newPoints a).length) :
    newTile a j i ∈ starInventory.stock :=
  (mem_star_iff _).mpr (Or.inr ((mem_N_iff _).mpr ⟨a,j,i,rfl⟩))

/-- The first two replacement sites are the fixed eastward entry edge. -/
theorem newPoints_start (a : Params) :
    ∃ rest, newPoints a = (31,2,0) :: (32,2,0) :: rest := by
  obtain ⟨ph,bit,first,final,hk⟩ := key_deposit a
  simp only [newPoints,hk]
  rw [Tile.Construction.Passes.Delay.DepositRepairGeometry.points,polyline_cleanCorners]
  have he : ∃ rest, Tile.Construction.Passes.Delay.DepositRepairGeometry.repairedExcursionCorners
      (Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph) bit first
          final = (32,5,0) :: rest := by
    cases first <;> cases final <;>
      dsimp [Tile.Construction.Passes.Delay.DepositRepairGeometry.repairedExcursionCorners,
        Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners,
            Tile.Construction.Passes.Delay.DepositRepairGeometry.translate]
    all_goals exact ⟨_,rfl⟩
  obtain ⟨rest,he⟩ := he
  simp only [Tile.Construction.Passes.Delay.DepositRepairGeometry.corners,he,List.cons_append,
      List.nil_append,
    polyline,List.drop_succ_cons,List.drop_zero]
  norm_num [axisSegment]

/-- A directional cover records support without any label comparison. -/
def PortCover {α : Type} (t : PhysicalTile 3 α) : Prop :=
  ∃ a b : Direction 3, ∀ e, t e ≠ none → e = a ∨ e = b

def ThreePorts {α : Type} (t : PhysicalTile 3 α) : Prop :=
  ∃ a b c : Direction 3, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    t a ≠ none ∧ t b ≠ none ∧ t c ≠ none

end Tile.Construction.Passes.Delay.DepositRepairStock


