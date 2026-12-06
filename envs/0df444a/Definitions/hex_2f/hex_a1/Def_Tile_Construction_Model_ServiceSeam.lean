-- Prove2me | Definitions.hex_2f.hex_a1.Def_Tile_Construction_Model_ServiceSeam
-- name    : Tile_Construction_Model_ServiceSeam
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T03:24:11.785791+00:00
-- url     : https://prove2.me/theorems/2fa1c7c6-2576-42dc-baa1-09ef5bf80fc1
-- title:
--   Tile.Construction.Model.ServiceSeam
-- statement:
--   The TDN_12 / Q6SER seam, per delivery (BOARD I2, the source analysis §4.1).
--
--   Definition layer of module `Tile.Construction.Model.ServiceSeam` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Model/ServiceSeam.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_76.hex_bd.Def_Tile_Construction_Model_ServiceInstallLayout
import Definitions.hex_a9.hex_41.Def_Tile_Construction_Probe_RowReset
import Definitions.hex_11.hex_4d.Def_Tile_Construction_Prefix_ReaderEvenTemplates
import Definitions.hex_87.hex_01.Def_Tile_Construction_Prefix_ReaderTemplates
import Definitions.hex_9c.hex_c0.Def_Tile_Construction_Chain_Chain
import Definitions.hex_6c.hex_e7.Def_Tile_Construction_Passes_Tdn_KSep
import Aesop.Search.Queue
import Batteries.Data.Fin.Lemmas
import Init.Classical
import Init.Control.Id
import Init.Core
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
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Log2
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
import Init.Prelude
import Init.PropLemmas
import Init.SizeOf
import Init.Util
import Init.WF
import Mathlib
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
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
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Sigma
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
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Notation
import Mathlib.Data.PNat.Xgcd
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
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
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
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.Notation
import Mathlib.Order.PropInstances
import Mathlib.Order.RelIso.Basic
import Mathlib.Order.SetNotation
import Mathlib.Order.SuccPred.Basic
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
import Mathlib.Topology.MetricSpace.Antilipschitz

set_option autoImplicit false

namespace Tile.Construction.Model.ServiceSeam

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Driver

open Tile.Construction.Passes.Tdn.TDNPieceGenerated

open Tile.Construction.Passes.Tdn.KTables

open Tile.Construction.Passes.Tdn.KPass

open Tile.Construction.Passes.Tdn.KSep

open Tile.Construction.Passes.Tdn.Chain

open Tile.Construction.Chain.Chain (cp)

open Tile.Construction.Probe.RowReset (posCell)

open Tile.Construction.Model.ServiceInstallLayout

open Tile.ATAM.R5Service (Edge)

/-- The station geometry `g` of the Q6SER of parity `odd` (`true`: `Q6serGen`,
`false`: `Q6serGenEven`), as lattice triples. -/
def qGeo (odd : Bool) (g : ℕ) : List Cell :=
  (if odd then Tile.Construction.Prefix.Q6serGen.qgeom g else
                  Tile.Construction.Prefix.Q6serGenEven.qgeom g).map posCell

/-- The bit a geometry reads: `1, 2, 6` read `1`, the others `0`. -/
def geoBit (g : ℕ) : Bool := g == 1 || g == 2 || g == 6

/-- The column differences `Δ = (n - k) - j` a TDN piece at slot `k` and a
Q6SER column `j ≤ n` can have, with the bit coupling at `Δ = 0`. -/
def canMeet (κ : Kind) (g : ℕ) (Δ : ℤ) : Bool :=
  (match κ with
    | .pre => decide (0 ≤ Δ)
    | .segE => decide (0 ≤ Δ)
    | .head => decide (Δ ≤ 0)
    | _ => true) &&
  (match κ with
    | .st b => Δ != 0 || geoBit g == b
    | _ => true)

/-- A TDN cell `c` (`y ≥ 16`) and a Q6SER cell `q` (`y ≤ 8`) that could meet:
same `y - 17`, `z + 7`, `x` difference a multiple of 32 with an admissible
column difference. -/
def pairHit (κ : Kind) (g : ℕ) (c q : Cell) : Bool :=
  decide (q.2.1 = c.2.1 - 17 ∧ q.2.2 = c.2.2 + 7) &&
    (decide ((q.1 - c.1) % 32 = 0) && canMeet κ g ((q.1 - c.1) / 32))

/-- **The finite check**: for both parities, every piece and every geometry,
no admissible pair of template cells meets. -/
def seamOK : Bool :=
  [false, true].all fun p => kinds.all fun κ => (List.range 7).all fun g =>
    ((kCells p κ).filter fun c => decide (16 ≤ c.2.1)).all fun c =>
      ((qGeo (!p) g).filter fun q => decide (q.2.1 ≤ 8)).all fun q => !pairHit κ g c q

/-- The column differences a TDN piece and a Q6SER column can have, without
the bit coupling. -/
def slotMeet (κ : Kind) (Δ : ℤ) : Bool :=
  match κ with
    | .pre => decide (0 ≤ Δ)
    | .segE => decide (0 ≤ Δ)
    | .head => decide (Δ ≤ 0)
    | _ => true

/-- The two read-guard alternatives of a Q6SER column. -/
def isGuard (q : Cell) : Bool :=
  decide (q = ((2 : ℤ), (0 : ℤ), (0 : ℤ))) || decide (q = ((2 : ℤ), (2 : ℤ), (0 : ℤ)))

/-- **The finite check without the bit**: for both pairings, every admissible
meeting of a TDN cell and a Q6SER cell is at a read guard. -/
def staticOK : Bool :=
  [false, true].all fun p => kinds.all fun κ => (List.range 7).all fun g =>
    ((kCells p κ).filter fun c => decide (16 ≤ c.2.1)).all fun c =>
      ((qGeo (!p) g).filter fun q => decide (q.2.1 ≤ 8)).all fun q =>
        !(decide (q.2.1 = c.2.1 - 17 ∧ q.2.2 = c.2.2 + 7) &&
          (decide ((q.1 - c.1) % 32 = 0) && slotMeet κ ((q.1 - c.1) / 32))) || isGuard q

/-- The receiver placement of a consumer-frame position at the input of edge
`e` (the formula of `Tile.Construction.Intake.Lane.laneCell`). -/
def recvCell (n : ℕ) (e : Edge) (x : Position 3) : Position 3 :=
  Tile.Construction.Chain.RetentionCommit.at_ n (slice.embed (destination e))
    (rotSide e.2 (gX n + x 0 + 1, gY n + x 1 - 1, x 2))

theorem rotSide_injective (s : Tile.ATAM.R5Service.Side) : Function.Injective (rotSide s) := by
  intro a a' h
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := a'
  fin_cases s <;> simp [rotSide] at h <;> ext <;> simp <;> omega

theorem recvCell_injective (n : ℕ) (e : Edge) : Function.Injective (recvCell n e) := by
  intro x x' h
  have h' : ∀ i, Tile.Construction.Chain.RetentionCommit.at_ n (slice.embed (destination e))
      (rotSide e.2 (gX n + x 0 + 1, gY n + x 1 - 1, x 2)) i =
      Tile.Construction.Chain.RetentionCommit.at_ n (slice.embed (destination e))
      (rotSide e.2 (gX n + x' 0 + 1, gY n + x' 1 - 1, x' 2)) i := fun i => congrFun h i
  have hv : rotSide e.2 (gX n + x 0 + 1, gY n + x 1 - 1, x 2) =
      rotSide e.2 (gX n + x' 0 + 1, gY n + x' 1 - 1, x' 2) := by
    have h0 := h' 0
    have h1 := h' 1
    have h2 := h' 2
    simp only [Tile.Construction.Chain.RetentionCommit.at_,
        Tile.Construction.Chain.RetentionHome.vec, add_right_inj] at h0 h1 h2
    ext
    · simpa using h0
    · simpa using h1
    · simpa using h2
  have hv' := rotSide_injective e.2 hv
  simp only [Prod.mk.injEq, add_left_inj, sub_left_inj] at hv'
  obtain ⟨h0, h1, h2⟩ := hv'
  funext i
  fin_cases i
  · exact (add_left_cancel h0)
  · exact (add_left_cancel h1)
  · exact h2

/-- **The handoff cells of edge `e`** for words of length `L`: the two read
guards `(2,0,0)`, `(2,2,0)` of every Q6SER column `j < L`, in the receiver's
frame. -/
def guardCells (n : ℕ) (e : Edge) (L : ℕ) : Set (Position 3) :=
  {y | ∃ j < L, ∃ q, isGuard q = true ∧ y = recvCell n e (cp j q)}

end Tile.Construction.Model.ServiceSeam


