-- Prove2me | Definitions.hex_5b.hex_02.Def_Tile_Assembly_Configuration_part2
-- name    : Tile_Assembly_Configuration_part2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:16:52.1873+00:00
-- url     : https://prove2.me/theorems/5b02666b-76e0-41d7-8343-7c36f46f8838
-- title:
--   Tile.Assembly.Configuration (part 2)
-- statement:
--   Generic partial configurations.
--
--   Part 2 of the definition layer of module `Tile.Assembly.Configuration` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: definitions, structures, instances and definition-supporting lemmas of the module that the Theorem 1.3 nodes need and the earlier parts do not contain, verbatim and in source order. It imports the earlier parts its declarations use and declares none of their names.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Assembly/Configuration.lean

import Definitions.hex_b1.hex_be.Def_Tile_Assembly_Configuration
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Insert

namespace Tile

namespace Configuration

/-- Two partial configurations agree wherever both are defined. -/
def Compatible {ι α : Type*} (a b : Configuration ι α) : Prop :=
  ∀ p x y, a p = some x → b p = some y → x = y

/-- The compatible join uses the left value when it exists. Compatibility
proves that this choice cannot discard a distinct right value. -/
def join {ι α : Type*} (a b : Configuration ι α) (_h : Compatible a b) :
    Configuration ι α := fun p =>
  match a p with
  | some x => some x
  | none => b p

/-- Overlay a finite approximation of `base` with a later configuration:
cells belonging to `base` are revealed only through `approx`, while cells
outside `base` are taken from `later`.  This is the raw dovetail operation for
two omega assembly streams. -/
def baseOverlay {ι α : Type*}
    (base approx later : Configuration ι α) : Configuration ι α :=
  fun p => match base p with
  | some _ => approx p
  | none => later p

/-- Pointwise extension is antisymmetric. -/
theorem IsSubconfiguration.antisymm {ι α : Type*}
    {a b : Configuration ι α}
    (hab : IsSubconfiguration a b) (hba : IsSubconfiguration b a) :
    a = b := by
  funext p
  cases ha : a p with
  | none =>
      cases hb : b p with
      | none => rfl
      | some value =>
          have := hba p value hb
          rw [ha] at this
          contradiction
  | some value =>
      exact (hab p value ha).symm

@[simp]
theorem baseOverlay_of_base_some {ι α : Type*}
    (base approx later : Configuration ι α) {p : ι} {value : α}
    (hbase : base p = some value) :
    baseOverlay base approx later p = approx p := by
  simp [baseOverlay, hbase]

@[simp]
theorem baseOverlay_of_base_none {ι α : Type*}
    (base approx later : Configuration ι α) {p : ι}
    (hbase : base p = none) :
    baseOverlay base approx later p = later p := by
  simp [baseOverlay, hbase]

/-- A base approximation is contained in its overlay. -/
theorem isSubconfiguration_baseOverlay {ι α : Type*}
    {base approx later : Configuration ι α}
    (happrox : IsSubconfiguration approx base) :
    IsSubconfiguration approx (baseOverlay base approx later) := by
  intro p value hvalue
  have hbase := happrox p value hvalue
  simp [baseOverlay, hbase, hvalue]

/-- An overlay is contained in the later configuration whenever
`approx <= base <= later`. -/
theorem baseOverlay_isSubconfiguration {ι α : Type*}
    {base approx later : Configuration ι α}
    (happrox : IsSubconfiguration approx base)
    (hlater : IsSubconfiguration base later) :
    IsSubconfiguration (baseOverlay base approx later) later := by
  intro p value hoverlay
  cases hbase : base p with
  | none => simpa [baseOverlay, hbase] using hoverlay
  | some baseValue =>
      have happroxValue : approx p = some value := by
        simpa [baseOverlay, hbase] using hoverlay
      have hbaseValue := happrox p value happroxValue
      exact hlater p value hbaseValue

/-- If the later configuration is exactly the base, the overlay reduces to
the approximation. -/
theorem baseOverlay_self_right {ι α : Type*}
    {base approx : Configuration ι α}
    (happrox : IsSubconfiguration approx base) :
    baseOverlay base approx base = approx := by
  funext p
  cases hbase : base p with
  | none =>
      cases happroxValue : approx p with
      | none => simp [baseOverlay, hbase]
      | some value =>
          have := happrox p value happroxValue
          rw [hbase] at this
          contradiction
  | some value => simp [baseOverlay, hbase]

/-- Revealing one cell that belongs to the base commutes with overlay. -/
theorem baseOverlay_place_approx {ι α : Type*} [DecidableEq ι]
    (base approx later : Configuration ι α) {p : ι} (value : α)
    (hbase : base p ≠ none) :
    baseOverlay base (approx.place p value) later =
      (baseOverlay base approx later).place p value := by
  funext q
  by_cases hqp : q = p
  · subst q
    cases hbaseValue : base p with
    | none => exact (hbase hbaseValue).elim
    | some baseValue =>
        rw [baseOverlay_of_base_some _ _ _ hbaseValue]
        simp [place]
  · cases hbaseQ : base q <;>
      simp [baseOverlay, hbaseQ, Configuration.place, hqp]

/-- Adding one cell outside the base commutes with overlay. -/
theorem baseOverlay_place_later {ι α : Type*} [DecidableEq ι]
    (base approx later : Configuration ι α) {p : ι} (value : α)
    (hbase : base p = none) :
    baseOverlay base approx (later.place p value) =
      (baseOverlay base approx later).place p value := by
  funext q
  by_cases hqp : q = p
  · subst q
    rw [baseOverlay_of_base_none _ _ _ hbase]
    simp [place]
  · cases hbaseQ : base q <;>
      simp [baseOverlay, hbaseQ, Configuration.place, hqp]

/-- Placements at distinct cells commute exactly. -/
theorem place_comm_of_ne {ι α : Type*} [DecidableEq ι]
    (c : Configuration ι α) {p q : ι} (x y : α) (hpq : p ≠ q) :
    (c.place p x).place q y = (c.place q y).place p x := by
  funext r
  by_cases hrp : r = p
  · subst r
    simp [place, hpq]
  · by_cases hrq : r = q
    · subst r
      simp [place, hrp]
    · simp [place, hrp, hrq]

/-- Placing the same payload at the same location preserves an existing
subconfiguration relation. -/
theorem IsSubconfiguration.place {ι α : Type*} [DecidableEq ι]
    {small large : Configuration ι α} (h : IsSubconfiguration small large)
    (p : ι) (value : α) :
    IsSubconfiguration (small.place p value) (large.place p value) := by
  intro q candidate hcandidate
  by_cases hqp : q = p
  · subst q
    simpa using hcandidate
  · rw [place_of_ne large value hqp]
    apply h q candidate
    rw [place_of_ne small value hqp] at hcandidate
    exact hcandidate

/-- If a common upper configuration already has the advertised value, then it
also contains the corresponding placement over any smaller configuration. -/
theorem place_le_of_le_of_value {ι α : Type*} [DecidableEq ι]
    {small large : Configuration ι α}
    (h : IsSubconfiguration small large) (p : ι) (value : α)
    (hp : large p = some value) :
    IsSubconfiguration (small.place p value) large := by
  intro q candidate hcandidate
  by_cases hqp : q = p
  · subst q
    have heq : value = candidate := by
      exact Option.some.inj ((place_same small p value).symm.trans hcandidate)
    simpa [heq] using hp
  · apply h q candidate
    simpa [place, hqp] using hcandidate

end Configuration

end Tile


