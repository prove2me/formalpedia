-- Prove2me | Definitions.hex_b1.hex_be.Def_Tile_Assembly_Configuration
-- name    : Tile_Assembly_Configuration
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:09:06.914518+00:00
-- url     : https://prove2.me/theorems/b1be7377-3a31-483b-9b61-aca70a852f8d
-- title:
--   Tile.Assembly.Configuration
-- statement:
--   Generic partial configurations.
--
--   Definition layer of module `Tile.Assembly.Configuration` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/Assembly/Configuration.lean

import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Insert

namespace Tile

/-- A single-valued partial placement of payloads at locations. -/
abbrev Configuration (ι : Type*) (α : Type*) := ι → Option α

namespace Configuration

/-- The empty partial configuration. -/
def empty {ι α : Type*} : Configuration ι α := fun _ => none

/-- The set of occupied locations. -/
def support {ι α : Type*} (c : Configuration ι α) : Set ι :=
  {p | c p ≠ none}

/-- A location is vacant. -/
def Vacant {ι α : Type*} (c : Configuration ι α) (p : ι) : Prop :=
  c p = none

/-- Every value of the smaller configuration is preserved by the larger one. -/
def IsSubconfiguration {ι α : Type*}
    (small large : Configuration ι α) : Prop :=
  ∀ p a, small p = some a → large p = some a

/-- Place one payload at a designated location, leaving every other location
unchanged. Freshness is a separate premise of growth theorems. -/
def place {ι α : Type*} [DecidableEq ι] (c : Configuration ι α)
    (p : ι) (x : α) : Configuration ι α :=
  fun q => if q = p then some x else c q

@[simp]
theorem empty_apply {ι α : Type*} (p : ι) :
    (empty : Configuration ι α) p = none := rfl

@[simp]
theorem mem_support {ι α : Type*} (c : Configuration ι α) (p : ι) :
    p ∈ c.support ↔ c p ≠ none := Iff.rfl

/-- Single-valued occupancy is the primitive fact behind the visual rule that
two different tile claims cannot occupy one cell. -/
theorem value_unique {ι α : Type*} {c : Configuration ι α} {p : ι} {x y : α}
    (hx : c p = some x) (hy : c p = some y) : x = y := by
  exact Option.some.inj (hx.symm.trans hy)

theorem isSubconfiguration_refl {ι α : Type*} (c : Configuration ι α) :
    IsSubconfiguration c c := by
  intro p x hx
  exact hx

theorem IsSubconfiguration.trans {ι α : Type*}
    {a b c : Configuration ι α}
    (hab : IsSubconfiguration a b) (hbc : IsSubconfiguration b c) :
    IsSubconfiguration a c := by
  intro p x hx
  exact hbc p x (hab p x hx)

/-- Pointwise extension can only enlarge occupied support. -/
theorem IsSubconfiguration.support_mono {ι α : Type*}
    {a b : Configuration ι α} (h : IsSubconfiguration a b) :
    a.support ⊆ b.support := by
  intro p hp
  cases hap : a p with
  | none => exact (hp hap).elim
  | some value =>
      have hbp : b p = some value := h p value hap
      simp [support, hbp]

@[simp]
theorem place_same {ι α : Type*} [DecidableEq ι]
    (c : Configuration ι α) (p : ι) (x : α) :
    c.place p x p = some x := by
  simp [place]

theorem place_of_ne {ι α : Type*} [DecidableEq ι]
    (c : Configuration ι α) {p q : ι} (x : α) (h : q ≠ p) :
    c.place p x q = c q := by
  simp [place, h]

/-- A fresh placement preserves every old value. -/
theorem isSubconfiguration_place {ι α : Type*} [DecidableEq ι]
    {c : Configuration ι α} {p : ι} {x : α} (hfree : Vacant c p) :
    IsSubconfiguration c (c.place p x) := by
  intro q y hy
  by_cases hqp : q = p
  · subst q
    rw [hfree] at hy
    contradiction
  · simpa [place, hqp] using hy

/-- Placing at one location adds exactly that support point. -/
theorem support_place {ι α : Type*} [DecidableEq ι]
    (c : Configuration ι α) (p : ι) (x : α) :
    (c.place p x).support = insert p c.support := by
  ext q
  by_cases hqp : q = p
  · subst q
    simp [support, place]
  · simp [support, place, hqp]

end Configuration

end Tile


