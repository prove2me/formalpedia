-- Prove2me | Definitions.hex_29.hex_2b.Def_Tile_Construction_Prefix_PrefixReader
-- name    : Tile_Construction_Prefix_PrefixReader
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T01:51:23.404141+00:00
-- url     : https://prove2.me/theorems/292ba8b3-7049-405c-90c2-d5e354ce5d7e
-- title:
--   Tile.Construction.Prefix.PrefixReader
-- statement:
--   The Q6SER restoration pass as a pass driver.
--
--   Definition layer of module `Tile.Construction.Prefix.PrefixReader` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim. It imports the statement(s) of `Tile_Construction_Prefix_PrefixReader_stationSides_parts`, which must be Proved before it is published.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/PrefixReader.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_6d.hex_38.Def_Tile_Construction_Prefix_ReaderOrder
import Definitions.hex_cb.hex_ea.Def_Tile_Construction_Prefix_ReaderStock
import Definitions.hex_a6.hex_ee.Def_Tile_Construction_Passes_Delay_TrvRouteExclusion_grp
import Init.Core
import Init.Data.Bool
import Init.Data.List.Basic
import Init.Data.List.Lemmas
import Init.Data.List.Zip
import Init.Data.Nat.Basic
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
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_87.hex_01.Def_Tile_Construction_Prefix_ReaderTemplates

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixReader

noncomputable section

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.ReaderWord (qrun)

/-- The physical tile of a stock row. -/
def tileOf (i : Nat) : PhysicalTile 3 Label := stock.tileAt (N := labelCount) i

/-- The physical station route read in state `s` with bit `b`. -/
def localMoves (s : QState) (b : Bool) : List (PhysicalMove 3 Label) :=
  (qtemplate s b).map (stock.decode (N := labelCount))

/-- The LU tile entered in state `s`. -/
def luTile (s : QState) : PhysicalTile 3 Label := tileOf (qLu s)

/-- The first tile of the working reset: the handoff of a completed row. -/
def headTile : PhysicalTile 3 Label := tileOf qHead

/-- The exit guard: at a nonfinal station the reset cell, at the final station
the next-LU cell. -/
def exitGuard (final : Bool) : Position 3 := if final then pos 31 1 1 else pos 31 2 0

/-- **The Q6SER pass** (odd generation parity), as a pass driver. -/
def q6serDriver : Driver 3 Label where
  State := QState
  step := fun s b => (qdelta s b).2
  shift := pos (-32) 0 0
  template := localMoves
  first := fun s _ => (pos (-1) 1 1, luTile s)
  exit := fun s b final =>
    if final then (pos 31 2 0, headTile) else (pos 31 1 1, luTile (qdelta s b).2)
  carried := fun _ b final => {readGuard b, exitGuard final}
  parent := fun _ _ _ => {pos (-1) 1 0}
  live := fun s b => qdone (qdelta s b).2

theorem localMoves_fst (s : QState) (b : Bool) :
    (localMoves s b).map Prod.fst = (qtemplate s b).map Prod.fst := by
  simp [localMoves, Tile.Checker.TreeStock.Stock.decode, Function.comp_def]

theorem pos_ext (p : Position 3) (x y z : ℤ) (h0 : p 0 = x) (h1 : p 1 = y) (h2 : p 2 = z) :
    p = pos x y z := by
  funext a
  fin_cases a
  · exact h0
  · exact h1
  · exact h2

/-- The coordinates of a station cell shifted `j` pitches west. -/
theorem shifted_apply (j : ℕ) (p : Position 3) :
    (Position.translate (q6serDriver.origin j) p) 0 = p 0 - 32 * j ∧
    (Position.translate (q6serDriver.origin j) p) 1 = p 1 ∧
    (Position.translate (q6serDriver.origin j) p) 2 = p 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [Position.translate_apply, Tile.Construction.Passes.Driver.Driver.origin_apply] <;>
    simp [q6serDriver, pos] <;> ring

/-- **The geometric core.** -/
theorem cells_apart (j : ℕ) (hj : 1 ≤ j) (c c' : Nat) (p p' : Position 3)
    (hp : qcellOK c p = true) (hp' : qcellOK c' p' = true) (hord : c ≠ 0 → c' ≠ 2) :
    Position.translate (q6serDriver.origin j) p ≠ p' := by
  intro heq
  obtain ⟨e0, e1, e2⟩ := shifted_apply j p
  rw [heq] at e0 e1 e2
  simp only [qcellOK, decide_eq_true_eq] at hp hp'
  obtain ⟨hpA, hpB⟩ := hp
  obtain ⟨hpA', hpB'⟩ := hp'
  have hj' : (1 : ℤ) ≤ j := by exact_mod_cast hj
  rcases le_or_gt 0 (p 2) with hz | hz
  · obtain ⟨hlo, hhi, hlf, hhf⟩ := hpA hz
    obtain ⟨hlo', hhi', hlf', hhf'⟩ := hpA' (by omega)
    -- only j = 1 with p on the east face and p' on the west face
    have hx' : p' 0 = -1 := by omega
    have hx : p 0 = 31 := by omega
    obtain ⟨hz', hne'⟩ := hlf' hx'
    rcases hhf hx with hfork | h6
    · apply hne'
      apply pos_ext
      · exact hx'
      · rw [e1, hfork]; rfl
      · rw [e2, hfork]; rfl
    · omega
  · obtain ⟨hx27, hT, hA⟩ := hpB hz
    obtain ⟨hx27', hT', hA'⟩ := hpB' (by omega)
    have h4 := hT' (hord hA)
    omega

/-- The order relation of the Q6SER stations: after a station whose successor
state cannot reach the trigger, no later state can. -/
def q6serFollows (s : QState) (b : Bool) (t : QState) : Prop :=
  qpost (qdelta s b).2 = true → qpost t = true

theorem order_parts (s : QState) (b : Bool) :
    (qpost s = true → qpost (qdelta s b).2 = true) ∧
    (qcls s b ≠ 0 → qpost (qdelta s b).2 = true) ∧
    (qcls s b = 2 → qpost s = false) := by
  have h := qorderOK_all s b
  unfold qorderOK at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro hp; rcases h1 with h | h
    · rw [hp] at h; exact absurd h (by decide)
    · exact h
  · intro hc; rcases h2 with h | h
    · exact h
    · exact absurd h hc
  · intro hc; rcases h3 with h | h
    · exact absurd hc h
    · exact h

end

end Tile.Construction.Prefix.PrefixReader


