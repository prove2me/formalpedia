-- Prove2me | Definitions.hex_f9.hex_13.Def_Tile_Construction_Chain_Templates
-- name    : Tile_Construction_Chain_Templates
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T23:44:59.04107+00:00
-- url     : https://prove2.me/theorems/f9135a1a-d6f1-4eec-add6-ab8457316bc8
-- title:
--   Tile.Construction.Chain.Templates
-- statement:
--   The chain templates from the generator schedules.
--
--   Definition layer of module `Tile.Construction.Chain.Templates` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Chain/Templates.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_0c.hex_ed.Def_Tile_Construction_Travel_Cells
import Definitions.hex_7d.hex_f4.Def_Tile_Construction_Passes_Delay_Stage
import Definitions.hex_69.hex_ad.Def_Tile_Construction_Chain_DelayBox
import Aesop.Search.Queue
import Batteries.Data.Fin.Lemmas
import Init.Core
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Bool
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
import Init.GetElem
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.Prelude
import Init.PropLemmas
import Init.WF
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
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
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.SDiff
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
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Size
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.SProd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.SetLike.Basic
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
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Antilipschitz

set_option autoImplicit false

namespace Tile.Construction.Chain.Templates

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Chain.Footprint

open Tile.Construction.Chain.RetentionHome (Lz Leg vec)

open Tile.Construction.Model.Scale (Pt rot rot1)

section Frames

variable (n : ℕ) (b : Position 3) (s : ℕ) (l : ChainLeg)

end Frames

/-- **TDN cells**: every leg-local position of the TDN position schedule over a word of
`L - 1` symbols after the first (any parity, bit, base).  The positions are those of every
pass `TDN.(j+1)` over any system (`tdnCells_iff_fullSched`, module `R5TdnNumericBridge`). -/
def tdnCells (n : ℕ) : Set Pt :=
  {v | ∃ (p bb : Bool) (w : List Bool) (u : Position 3), (w.length : ℤ) + 1 = Lz n ∧
      ∃ q ∈ Tile.Construction.Passes.Tdn.KPass.fullCells p bb w u, v =
          Tile.Construction.Chain.TdnBox.legLocal w u q}

/-- **TRAVEL station cells**: every leg-local position of the TRAVEL position schedule over a
row of `L` symbols (any parity, start state). -/
def travelCells (n : ℕ) : Set Pt :=
  {v | ∃ (p : Bool) (st : Fin Tile.Construction.Travel.Cells.nStates) (w : List Bool),
      (w.length : ℤ) = Lz n ∧
      ∃ q ∈ Tile.Construction.Travel.Cells.runCells p st w, v =
          Tile.Construction.Travel.ChainTravelBox.legLocal w.length q}

/-- **DELAY cells of pass `i`**: the round-`i` cells of an admissible word of length `L`
(first symbol `1`, at least two symbols), in the leg frame. -/
def delayCells (n : ℕ) (i : ℤ) : Set Pt :=
  {v | ∃ (p0 : Tile.Construction.Passes.Delay.Control.Parity) (w : List Bool) (g : ℕ), w.head? =
      some true ∧
    2 ≤ w.length ∧ (w.length : ℤ) = Lz n ∧ (g : ℤ) = i ∧ g ≤
        Tile.Construction.Passes.Delay.Stage.lastPass w ∧
      ∃ c, Tile.Construction.Passes.Delay.Stage.RoundCell p0 w g c ∧ v =
          Tile.Construction.Chain.DelayBox.dlyLocal w.length g c}

/-- The generator kind of a chain leg. -/
inductive GenKind
  | out
  | lift
  | travel
  | delay
  | tdm
  | tdn
  deriving DecidableEq

/-- The template box kind of a generator kind. -/
def GenKind.template : GenKind → Kind
  | .delay => .dly
  | _ => .std

/-- The kinds of chain 0: OUT, LIFT, stages 1-2, TDN. -/
def kinds0 : List GenKind := [.out, .lift, .travel, .travel, .tdn]

/-- The kinds of chain 1: OUT, LIFT, stage 1, DELAY, stages 2-3, TDN. -/
def kinds1 : List GenKind := [.out, .lift, .travel, .delay, .travel, .travel, .tdn]

/-- The kinds of chain 3: OUT, LIFT, stage 1, DELAY, stage 2, TDM, DELAY, stage 3, DELAY,
stages 4-5, TDN. -/
def kinds3 : List GenKind :=
  [.out, .lift, .travel, .delay, .travel, .tdm, .delay, .travel, .delay, .travel, .travel, .tdn]

/-- The 24 chain legs tagged with their generator kinds. -/
def chainRoles (n : ℕ) : List (ChainLeg × GenKind) :=
  (chain0 n).zip kinds0 ++ (chain1 n).zip kinds1 ++ (chain3 n).zip kinds3

/-- The template kind of every tagged leg is its generator kind's. -/
theorem roles_template (n : ℕ) : ∀ p ∈ chainRoles n, p.1.kind = p.2.template := by
  simp [chainRoles, chain0, chain1, chain3, kinds0, kinds1, kinds3, GenKind.template]

/-- **The kinds whose tables are not yet in Lean**: the leg-local cells of the OUT, LIFT
and TDM passes and of the TRAVEL keyed return routes, each with its box. -/
structure GenBoxes (n : ℕ) where
  /-- OUT pass cells (pass index `i`). -/
  out : ℤ → Set Pt
  out_box : ∀ i u, u ∈ out i → stdBox n u
  /-- LIFT pass cells. -/
  lift : ℤ → Set Pt
  lift_box : ∀ i u, u ∈ lift i → stdBox n u
  /-- TDM pass cells. -/
  tdm : ℤ → Set Pt
  tdm_box : ∀ i u, u ∈ tdm i → stdBox n u
  /-- TRAVEL keyed return route cells (past the route head). -/
  trvRoute : ℤ → Set Pt
  trvRoute_box : ∀ i u, u ∈ trvRoute i → stdBox n u

variable {n : ℕ}

/-- The leg-local cells of pass `i` of a generator kind. -/
def kindCells (n : ℕ) (G : GenBoxes n) : GenKind → ℤ → Set Pt
  | .out => G.out
  | .lift => G.lift
  | .tdm => G.tdm
  | .travel => fun i => travelCells n ∪ G.trvRoute i
  | .tdn => fun _ => tdnCells n
  | .delay => delayCells n

end Tile.Construction.Chain.Templates

open Tile.Construction.Chain.Templates in
#print axioms roles_template


