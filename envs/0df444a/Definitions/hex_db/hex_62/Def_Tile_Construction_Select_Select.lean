-- Prove2me | Definitions.hex_db.hex_62.Def_Tile_Construction_Select_Select
-- name    : Tile_Construction_Select_Select
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:58:25.368852+00:00
-- url     : https://prove2.me/theorems/db627a3f-ad9b-4e58-be62-92d6b363d1cf
-- title:
--   Tile.Construction.Select.Select
-- statement:
--   The SELECT pass as a driver with declared choices (ROUND3 6.8; P9, P15).
--
--   Definition layer of module `Tile.Construction.Select.Select` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/Select.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_76.hex_52.Def_Tile_Construction_Select_Base
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.Tuple.Basic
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
import Mathlib.Tactic

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

namespace Data

variable (D : Data)

/-- The option chosen at `(s, b)` by the act `a`: the second option when `a`
and there are two, else the first. -/
def pick (s : ℕ) (b a : Bool) : Bool × ℕ :=
  if a = true ∧ (D.opts s b).length = 2 then (D.opts s b).getD 1 (false, 0)
  else (D.opts s b).getD 0 (false, 0)

/-- The row of the chosen option. -/
def rowOf (s : ℕ) (b a : Bool) : Row := ⟨s, b, (D.pick s b a).1, (D.pick s b a).2⟩

/-- The declared alternative: the other option's choice-cell tile, if there
are two options. -/
def altOf (s : ℕ) (b a : Bool) : Option PTile :=
  if (D.opts s b).length = 2 then
    some (D.tile (D.choiceKind b (D.pick s b (!a)).1) (D.rowOf s b (!a)))
  else none

/-- The read guard: the losing read branch's cell. -/
def readGuard (b : Bool) : Position 3 := if b then pos 2 0 0 else pos 2 2 0

/-- The exit guard: the fork face that must not grow. -/
def exitGuard (final : Bool) : Position 3 := if final then pos 31 1 1 else pos 31 2 0

/-- The exit cell next to the fork `(31, 1, 0)`. -/
def exitPos (final : Bool) : Position 3 := if final then pos 31 2 0 else pos 31 1 1

/-- The station blockers as a list. -/
def occList (b final : Bool) : List (Position 3) := [pos (-1) 1 0, readGuard b, exitGuard final]

/-- **The SELECT driver** on the data `D`. -/
abbrev driver : Driver 3 Label where
  State := Fin D.n
  Sym := Bool × Bool
  step := fun s σ =>
    if h : (D.pick s σ.1 σ.2).2 < D.n then ⟨(D.pick s σ.1 σ.2).2, h⟩ else s
  shift := pos (-32) 0 0
  template := fun s σ =>
    (D.slots σ.1 (D.pick s σ.1 σ.2).1).map
      (D.slotEntry (D.rowOf s σ.1 σ.2) (D.altOf s σ.1 σ.2))
  first := fun s _ => (pos (-1) 1 1, D.luTile s)
  exit := fun s σ final => D.exitMove final (pos 31 1 0) (D.rowOf s σ.1 σ.2)
  carried := fun _ σ final => {readGuard σ.1, exitGuard final}
  parent := fun _ _ _ => {pos (-1) 1 0}
  live := fun s σ => decide (D.keyOf (D.pick s σ.1 σ.2).2 ∈ D.liveKeys)

/-- The zero-origin extent predicate of a station cell (as `counterExtent`). -/
def geomB (p : Position 3) : Bool :=
  decide (-1 ≤ p 0) && decide (p 0 ≤ 31) &&
  (!(decide (p 0 = -1)) || (decide (p 2 ≤ 2) && !(decide (p = pos (-1) 1 0)))) &&
  (!(decide (p 0 = 31)) || decide (p = pos 31 1 0) || decide (6 ≤ p 2))

/-- **The finite facts of a symbolic SELECT stock**, each a closed Boolean
check on the data. -/
structure WF : Prop where
  optLen : D.optTable.length = 2 * D.n
  opts : D.optTable.all (fun l => decide (1 ≤ l.length) && decide (l.length ≤ 2) &&
    l.all fun o => decide (o.2 < D.n)) = true
  complete : D.completeB = true
  optsFun : D.optTable.all (fun l => decide ((l.map Prod.fst).Nodup)) = true
  routes : ∀ b bp final : Bool, D.routeB b bp final (occList b final) (D.slots b bp) = true
  nodup : ∀ b bp final : Bool, (((D.slots b bp).map Prod.fst) ++ [exitPos final]).Nodup
  head : ∀ b bp : Bool, (D.slots b bp).head? = some (pos (-1) 1 1, D.luKind, Mode.plain)
  last : ∀ b bp : Bool, ((D.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0)
  choice : ∀ b bp : Bool, (D.slots b bp).all (fun x =>
    !(decide (x.2.2 = Mode.choice)) || decide (x.2.1 = D.choiceKind b bp)) = true
  choiceMem : ∀ b bp : Bool, (D.slots b bp).any (fun x => decide (x.2.1 = D.choiceKind b bp)) = true
  luClosed : closedB D.luKind [Sel.s] = true
  geometry : ∀ b bp : Bool, (D.slots b bp).all (fun x => geomB x.1) = true

variable {D}

theorem WF.opts_prop (hW : D.WF) (s : ℕ) (hs : s < D.n) (b : Bool) :
    1 ≤ (D.opts s b).length ∧ (D.opts s b).length ≤ 2 ∧ ∀ o ∈ D.opts s b, o.2 < D.n := by
  have hi : 2 * s + b.toNat < D.optTable.length := by
    rw [hW.optLen]; cases b <;> simp [Bool.toNat] <;> omega
  have hmem : D.opts s b ∈ D.optTable := by
    unfold Data.opts
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  have h := List.all_eq_true.mp hW.opts _ hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem WF.opts_cases (hW : D.WF) (s : ℕ) (hs : s < D.n) (b : Bool) :
    (∃ o, D.opts s b = [o]) ∨ ∃ o₀ o₁, D.opts s b = [o₀, o₁] := by
  obtain ⟨h1, h2, -⟩ := hW.opts_prop s hs b
  rcases hl : D.opts s b with _ | ⟨o₀, _ | ⟨o₁, _ | ⟨o₂, l⟩⟩⟩
  · rw [hl] at h1; simp at h1
  · exact Or.inl ⟨o₀, rfl⟩
  · exact Or.inr ⟨o₀, o₁, rfl⟩
  · rw [hl] at h2; simp at h2

theorem WF.pick_mem (hW : D.WF) (s : ℕ) (hs : s < D.n) (b a : Bool) :
    D.pick s b a ∈ D.opts s b := by
  unfold pick
  rcases hW.opts_cases s hs b with ⟨o, ho⟩ | ⟨o₀, o₁, ho⟩ <;> rw [ho] <;> cases a <;> simp

theorem WF.rowOf_mem (hW : D.WF) (s : ℕ) (hs : s < D.n) (b a : Bool) :
    D.rowOf s b a ∈ D.rows :=
  (D.mem_rows _).2 ⟨hs, hW.pick_mem s hs b a⟩

/-- The launch tile of any row is `LU` of its source. -/
theorem WF.tile_lu (hW : D.WF) (r : Row) : D.tile D.luKind r = D.luTile r.s := by
  unfold luTile
  apply D.closedB_sound D.luKind [Sel.s] hW.luClosed
  rfl

theorem WF.luTile_mem (hW : D.WF) (t : ℕ) (ht : t < D.n) : D.luTile t ∈ D.stock := by
  have hr := hW.rowOf_mem t ht false false
  have hx : ((pos (-1) 1 1, D.luKind, Mode.plain) : Slot) ∈
      D.slots false (D.pick t false false).1 :=
    List.mem_of_mem_head? (hW.head _ _)
  have := D.tile_mem_stock _ hr _ hx
  rwa [hW.tile_lu] at this

theorem exitMove_fst (final : Bool) (r : Row) :
    (D.exitMove final (pos 31 1 0) r).1 = exitPos final := by
  cases final
  · show nbr (pos 31 1 0) zp = pos 31 1 1; decide
  · show nbr (pos 31 1 0) yp = pos 31 2 0; decide

/-- The per-cell extent of the SELECT templates (the counter's slab). -/
def selectExtent (hW : D.WF) : D.driver.Extent where
  axis := 0
  lo := -1
  hi := 31
  Lo := fun q => q 2 ≤ 2 ∧ q ≠ pos (-1) 1 0
  Hi := fun q => q = pos 31 1 0 ∨ 6 ≤ q 2
  lo_lt_hi := by norm_num
  shift_axis := by simp [driver, pos]
  extent := by
    intro s σ q hq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
    have h := List.all_eq_true.mp (hW.geometry σ.1 _) x hx
    simp only [geomB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1, h.1.1.2⟩
  lo_face := by
    intro s σ q hq hlo
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
    have h := List.all_eq_true.mp (hW.geometry σ.1 _) x hx
    simp only [geomB, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at h
    have := h.1.2
    simp only [slotEntry] at hlo ⊢
    rcases this with h1 | ⟨h2, h3⟩
    · exact absurd hlo h1
    · exact ⟨h2, h3⟩
  hi_face := by
    intro s σ q hq hhi
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
    have h := List.all_eq_true.mp (hW.geometry σ.1 _) x hx
    simp only [geomB, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at h
    have := h.2
    simp only [slotEntry] at hhi ⊢
    rcases this with (h1 | h2) | h3
    · exact absurd hhi h1
    · exact Or.inl h2
    · exact Or.inr h3
  faces_apart := by
    rintro q (rfl | h6) ⟨h1, h2⟩
    · apply h2
      funext axis
      fin_cases axis <;> simp [driver, pos, Position.translate_apply]
    · simp [driver, pos, Position.translate_apply] at h1
      omega
  exit_extent := by
    intro s σ _
    show -1 ≤ (D.exitMove true (pos 31 1 0) _).1 0 ∧ (D.exitMove true (pos 31 1 0) _).1 0 ≤ 31
    rw [exitMove_fst]
    decide
  exit_lo := by
    intro s σ _ h
    exfalso
    change (D.exitMove true (pos 31 1 0) _).1 0 = -1 at h
    rw [exitMove_fst] at h
    revert h
    decide

/-- The machine table's run: the state after reading a word of `(bit, act)`
symbols. -/
def tableRun (D : Data) : ℕ → List (Bool × Bool) → ℕ
  | s, [] => s
  | s, σ :: w => tableRun D (D.pick s σ.1 σ.2).2 w

end Data

end Tile.Construction.Select.Select


