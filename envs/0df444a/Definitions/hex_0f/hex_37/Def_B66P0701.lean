-- Prove2me | Definitions.hex_0f.hex_37.Def_B66P0701
-- name    : B66P0701
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:33:47.632578+00:00
-- url     : https://prove2.me/theorems/0f372ba8-033a-5372-b5bf-ae1daedc5afa
-- title:
--   Weighted chip allocations with full remainder
-- statement:
--   For each finite track and type set, record nonnegative integral chip multiplicities and positive real weights, with the stated totals and track loads.
-- source:
--   Formalized research result, inventory entry P07-01.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.BigOperators

namespace ChipRemainder

/-- The load of an outside track in a weighted chip configuration. -/
def outsideLoad {Types Tracks : Type*} [Fintype Types]
    (weight : Types → ℝ) (chips : Types → Tracks → ℕ) (track : Tracks) : ℝ :=
  ∑ typ : Types, (chips typ track : ℝ) * weight typ

/-- A track occupied by exactly one chip has to carry the full outside quota
on that chip's type. -/
theorem singleton_track_weight {Types Tracks : Type*} [Fintype Types]
    [DecidableEq Types] (weight : Types → ℝ)
    (chips : Types → Tracks → ℕ) (track : Tracks) (typ : Types)
    (hcounts : ∀ other, chips other track = if other = typ then 1 else 0)
    (hquota : outsideLoad weight chips track = 2) :
    weight typ = 2 := by
  unfold outsideLoad at hquota
  simp [hcounts, Finset.sum_ite_eq'] at hquota
  exact hquota

/-- A weight-2 type occupies an outside track alone: its count is one and
every other type has count zero there. -/
theorem weight_two_track_alone {Types Tracks : Type*} [Fintype Types]
    [DecidableEq Types] (weight : Types → ℝ)
    (chips : Types → Tracks → ℕ) (track : Tracks) (typ : Types)
    (hweight : weight typ = 2)
    (hpositive : ∀ t, 0 < weight t)
    (hocc : 0 < chips typ track)
    (hquota : outsideLoad weight chips track = 2) :
    chips typ track = 1 ∧ ∀ other, other ≠ typ → chips other track = 0 := by
  have hterm : (chips typ track : ℝ) * weight typ ≤ outsideLoad weight chips track := by
    unfold outsideLoad
    exact Finset.single_le_sum
      (s := Finset.univ) (f := fun t : Types => (chips t track : ℝ) * weight t)
      (fun t ht => mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpositive t)))
      (Finset.mem_univ typ)
  have hcount_le : chips typ track ≤ 1 := by
    have hcast : (chips typ track : ℝ) ≤ 1 := by
      rw [hweight] at hterm
      rw [hquota] at hterm
      nlinarith
    exact_mod_cast hcast
  have hone : chips typ track = 1 :=
    Nat.le_antisymm hcount_le (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hocc))
  refine ⟨hone, ?_⟩
  intro other hne
  have hpair :
      (chips typ track : ℝ) * weight typ +
        (chips other track : ℝ) * weight other ≤ outsideLoad weight chips track := by
    unfold outsideLoad
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun x : Types => (chips x track : ℝ) * weight x)
      (s := ({other, typ} : Finset Types)) (t := Finset.univ)
      (Finset.subset_univ _)
      (fun x hx hnot => mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpositive x)))
    rw [Finset.sum_pair hne] at hsum
    nlinarith
  have hother_zero :
      (chips other track : ℝ) * weight other = 0 := by
    rw [hone, hweight] at hpair
    rw [hquota] at hpair
    norm_num at hpair
    have hnonneg : 0 ≤ (chips other track : ℝ) * weight other :=
      mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpositive other))
    linarith
  have hcast : (chips other track : ℝ) = 0 :=
    (mul_eq_zero.mp hother_zero).resolve_right (ne_of_gt (hpositive other))
  exact_mod_cast hcast

/-- A weight-2 type whose chips are all outside needs at least one distinct
outside track per chip. -/
theorem weight_two_type_tracks {Types Tracks : Type*} [Fintype Types]
    [DecidableEq Types] [Fintype Tracks] [DecidableEq Tracks]
    (weight : Types → ℝ) (chips : Types → Tracks → ℕ) (typ : Types)
    (m : ℕ) (hweight : weight typ = 2)
    (hpositive : ∀ t, 0 < weight t)
    (hquota : ∀ track, outsideLoad weight chips track = 2)
    (hchips : ∑ track : Tracks, chips typ track = m) :
    m ≤ Fintype.card Tracks := by
  have hbound : ∀ track, chips typ track ≤ 1 := by
    intro track
    by_cases hz : chips typ track = 0
    · simp [hz]
    · have hocc : 0 < chips typ track := Nat.pos_of_ne_zero hz
      have hone := (weight_two_track_alone weight chips track typ
        hweight hpositive hocc (hquota track)).1
      simpa [hone]
  calc
    m = ∑ track : Tracks, chips typ track := hchips.symm
    _ ≤ ∑ _track : Tracks, 1 := Finset.sum_le_sum (fun track _ => hbound track)
    _ = Fintype.card Tracks := by simp

/-- A finite weighted allocation: each type has `m` chips, the central track
has total weight one, and every outside track has total weight two. -/
structure Allocation (T E : Type) [Fintype T] [Fintype E] (m : ℕ) where
  weight : T → ℝ
  center : T → ℕ
  outside : T → E → ℕ
  positive : ∀ t, 0<weight t
  quota : ∀ t, center t + ∑ e, outside t e = m
  center_load : (∑ t, (center t:ℝ)*weight t) = 1
  outside_load : ∀ e, (∑ t, (outside t e:ℝ)*weight t)=2

/-- Achievability with `t` types and impossibility with fewer. -/
def ExactMinimum (m E t : ℕ) : Prop :=
  Nonempty (Allocation (Fin t) (Fin E) m) ∧
    ∀ s, Allocation (Fin s) (Fin E) m → t≤s

end ChipRemainder


