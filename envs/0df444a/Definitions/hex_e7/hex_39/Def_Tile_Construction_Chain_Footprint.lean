-- Prove2me | Definitions.hex_e7.hex_39.Def_Tile_Construction_Chain_Footprint
-- name    : Tile_Construction_Chain_Footprint
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:59:19.85377+00:00
-- url     : https://prove2.me/theorems/e739aa07-43c1-43d5-b277-e8b3464f11aa
-- title:
--   Tile.Construction.Chain.Footprint
-- statement:
--   The own chains of an R5 block avoid the receiving strips.
--
--   Definition layer of module `Tile.Construction.Chain.Footprint` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Chain/Footprint.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_e7.hex_f2.Def_Tile_Construction_Chain_RetentionHome
import Aesop.Search.Queue
import Batteries.Data.Fin.Lemmas
import Init.Core
import Init.Prelude
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.AbsoluteValue.Basic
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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Size
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Relation
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Antilipschitz

set_option autoImplicit false

namespace Tile.Construction.Chain.Footprint

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Chain.RetentionHome

open Tile.Construction.Model.Scale (Pt rot rot1)

/-- `R = passRows n` as an integer. -/
def Rz (n : ℕ) : ℤ := (Tile.Construction.Model.Scale.passRows n : ℤ)

/-- The OUT/LIFT reference row `yF = -a + 1 + 17R`, `a = 17h + 57`. -/
def yF (n : ℕ) : ℤ := -(17 * hz n + 57) + 1 + 17 * Rz n

/-- The last DELAY pass index `⌈32(L-1)/17⌉ = ⌊(32(L-1) + 16)/17⌋`. -/
def dlyLast (n : ℕ) : ℤ := (32 * (Lz n - 1) + 16) / 17

/-- The pass template of a leg. -/
inductive Kind
  | std
  | dly
  deriving DecidableEq

/-- A chain leg: its transport leg and its template kind. -/
structure ChainLeg where
  leg : Leg
  kind : Kind

/-- The R1 pass box. -/
def stdBox (n : ℕ) (u : Pt) : Prop :=
  -3 ≤ u.1 ∧ u.1 ≤ 32 * Lz n ∧ -1 ≤ u.2.1 ∧ u.2.1 ≤ 25 ∧ -8 ≤ u.2.2 ∧ u.2.2 ≤ 18

/-- The DELAY pass box: the last pass's gate route reaches `x = 32L + 19` and the first
pass's prefix reaches `y = -15` (`Tile.Construction.Chain.DelayBox.ExactBox`). -/
def dlyBox (n : ℕ) (u : Pt) : Prop :=
  -3 ≤ u.1 ∧ u.1 ≤ 32 * Lz n + 19 ∧ -15 ≤ u.2.1 ∧ u.2.1 ≤ 25 ∧ -8 ≤ u.2.2 ∧ u.2.2 ≤ 18

/-- The template box of a kind. -/
def kindBox (n : ℕ) : Kind → Pt → Prop
  | .std => stdBox n
  | .dly => dlyBox n

section Legs

variable (n : ℕ)

local notation "P" => Tile.Construction.Model.Scale.px (Lz n)

local notation "h" => hz n

local notation "R" => Rz n

local notation "L" => Lz n

local notation "Y" => yF n

local notation "D" => dlyLast n

/-- The frame-1 translation of chain 1 (`(-5, 32L + 17, 0)`). -/
def T1 : Pt := (-5, 32 * L + 17, 0)

/-- The frame-1 translation of chain 3. -/
def T31 : Pt := (-5, 32 * L + 51, 0)

/-- The frame-2 translation of chain 3. -/
def T32 : Pt := (32 * L + 102, 39, 0)

/-- The frame-3 translation of chain 3. -/
def T33 : Pt := (90, -32 * L - 17, 0)

/-- Chain 0: OUT, LIFT, TRAVEL stages 1-2, TDN (12). -/
def chain0 : List ChainLeg :=
  [ ⟨⟨P, Y - 17, 63, 0, (0, 0, 0), 0, 0, 0⟩, .std⟩,
    ⟨⟨P, Y, 63, 0, (0, 0, 0), 7, 0, 2⟩, .std⟩,
    ⟨⟨P, Y + 51, 84, 0, (0, 0, 0), 0, 0, 2 * h + 1 - R⟩, .std⟩,
    ⟨⟨P, Y + 51 + 17 * (2 * h + 2 - R), 84, 0, (0, 0, 0), 0, 0, 2⟩, .std⟩,
    ⟨⟨P, 17 * h + 80, 84, 0, (0, 0, 0), -7, 0, 11⟩, .std⟩ ]

/-- Chain 1: OUT, LIFT, stage 1, DELAY, (frame 1) stages 2-3, TDN (9). -/
def chain1 : List ChainLeg :=
  [ ⟨⟨P, Y - 17, 42, 0, (0, 0, 0), 0, 0, 0⟩, .std⟩,
    ⟨⟨P, Y, 42, 0, (0, 0, 0), 7, 0, 2⟩, .std⟩,
    ⟨⟨P, Y + 51, 63, 0, (0, 0, 0), 0, 0, h - R + 1⟩, .std⟩,
    ⟨⟨P, 29, 63, 0, (0, 0, 0), 0, 0, D⟩, .dly⟩,
    ⟨⟨0, 0, 63, 1, T1 n, 0, 0, h + 4⟩, .std⟩,
    ⟨⟨0, 17 * (h + 5), 63, 1, T1 n, 0, 0, 2⟩, .std⟩,
    ⟨⟨0, 17 * h + 136, 63, 1, T1 n, -7, 0, 8⟩, .std⟩ ]

/-- Chain 3: OUT, LIFT, stage 1, DELAY, (frame 1) stage 2, TDM, DELAY, (frame 2)
stage 3, DELAY, (frame 3) stages 4-5, TDN (3). -/
def chain3 : List ChainLeg :=
  [ ⟨⟨P, Y - 17, 21, 0, (0, 0, 0), 0, 0, 0⟩, .std⟩,
    ⟨⟨P, Y, 21, 0, (0, 0, 0), 7, 0, 2⟩, .std⟩,
    ⟨⟨P, Y + 51, 42, 0, (0, 0, 0), 0, 0, h - R + 3⟩, .std⟩,
    ⟨⟨P, 63, 42, 0, (0, 0, 0), 0, 0, D⟩, .dly⟩,
    ⟨⟨0, 0, 42, 1, T31 n, 0, 0, 3⟩, .std⟩,
    ⟨⟨0, 68, 42, 1, T31 n, -7, 0, 2⟩, .std⟩,
    ⟨⟨0, 119, 21, 1, T31 n, 0, 0, D⟩, .dly⟩,
    ⟨⟨0, 0, 21, 2, T32 n, 0, 0, 3⟩, .std⟩,
    ⟨⟨0, 68, 21, 2, T32 n, 0, 0, D⟩, .dly⟩,
    ⟨⟨0, 0, 21, 3, T33 n, 0, 0, h + 15⟩, .std⟩,
    ⟨⟨0, 17 * h + 272, 21, 3, T33 n, 0, 0, 2⟩, .std⟩,
    ⟨⟨0, 17 * h + 323, 21, 3, T33 n, -7, 0, 2⟩, .std⟩ ]

end Legs

/-- All legs of a block's own chains 0, 1, 3 (side 0). -/
def chainLegs (n : ℕ) : List ChainLeg := chain0 n ++ chain1 n ++ chain3 n

/-- The closed-form facts `omega` needs. -/
theorem params (n : ℕ) :
    Tile.Construction.Model.Repr.halfScale n = 17 * hz n + 170 ∧ 14 ≤ Rz n ∧ Rz n + 16 ≤ hz n ∧
      32 * Lz n + 17 * Rz n + 320 ≤ 17 * hz n + 57 ∧
      17 * hz n + 57 ≤ 32 * Lz n + 17 * Rz n + 336 ∧ 1 ≤ Lz n := by
  have hH := halfScale_eq n
  have hR := Tile.Construction.Model.Scale.passRows_add_le_height n
      (Tile.Construction.Model.Scale.widths n).1 (Tile.Construction.Model.Scale.widths n).2
  have hb := Tile.Construction.Model.Scale.radius_bounds n
      (Tile.Construction.Model.Scale.widths n).1 (Tile.Construction.Model.Scale.widths n).2
  have ha := Tile.Construction.Model.Scale.radius_eq n (Tile.Construction.Model.Scale.widths n).1
      (Tile.Construction.Model.Scale.widths n).2
  have hL : 1 ≤ Tile.Construction.Model.Scale.wordLengthR5 n := by
    unfold Tile.Construction.Model.Scale.wordLengthR5
        Tile.Construction.Model.Scale.wordLength; omega
  refine ⟨hH, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Rz, hz, Lz, Tile.Construction.Model.Scale.heightR5,
        Tile.Construction.Model.Scale.wordLengthR5] at * <;>
    simp only [Tile.Construction.Model.Scale.passRows] at * <;> omega

/-- **The per-pass templates of the chain legs**: the local cells of pass `i` of leg `l`,
inside the leg's template box. -/
structure ChainTemplates (n : ℕ) where
  /-- The local cells of pass `i` of leg `l`. -/
  cells : ChainLeg → ℤ → Set Pt
  /-- Every local cell lies in the template box of its kind. -/
  box : ∀ l i u, u ∈ cells l i → kindBox n l.kind u

end Tile.Construction.Chain.Footprint


