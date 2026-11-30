-- Prove2me | Definitions.hex_1e.hex_07.Def_B66S0308
-- name    : B66S0308
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:41:00.729408+00:00
-- url     : https://prove2.me/theorems/1e075672-47d5-52b7-839c-718d4d67e807
-- title:
--   Paired real capacity allocation
-- statement:
--   Finite positive capacities, two equal quota allocations, and the separate counts of shared left and right coordinates.
-- source:
--   Formalized research result, inventory entry S03-08.

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic

noncomputable section

open scoped BigOperators

namespace PairedCapacity

/-- Two allocations of the same quota across finite pairs, with each pair
having a finite capacity. -/
structure Instance (n : ℕ) where
  capacity : Fin n → ℝ
  left : Fin n → ℝ
  right : Fin n → ℝ
  quota : ℝ
  total : ℝ
  capacity_pos : ∀ j, 0 < capacity j
  left_bounds : ∀ j, 0 ≤ left j ∧ left j ≤ capacity j
  right_bounds : ∀ j, 0 ≤ right j ∧ right j ≤ capacity j
  quota_left : ∑ j, left j = quota
  quota_right : ∑ j, right j = quota
  total_capacity : ∑ j, capacity j = total
  above_half : quota > total / 2

def Instance.sharedX {n : ℕ} (p : Instance n) : Finset (Fin n) :=
  Finset.univ.filter fun j => 0 < p.left j ∧ 0 < p.right j

def Instance.sharedY {n : ℕ} (p : Instance n) : Finset (Fin n) :=
  Finset.univ.filter fun j => p.left j < p.capacity j ∧ p.right j < p.capacity j

def Instance.intersectionSize {n : ℕ} (p : Instance n) : ℕ :=
  p.sharedX.card + p.sharedY.card

def Configuration {n : ℕ} (base p : Instance n) : Prop :=
  p.capacity = base.capacity ∧ p.quota = base.quota ∧ p.total = base.total

def deficit {n : ℕ} (p : Instance n) : ℝ := 2 * p.quota - p.total

/-- The cardinal threshold defining k: every set whose capacity reaches the
quota deficit has cardinal at least k. -/
def CapacityThreshold {n : ℕ} (p : Instance n) (k : ℕ) : Prop :=
  ∀ s : Finset (Fin n), deficit p ≤ (∑ j ∈ s, p.capacity j) → k ≤ s.card

end PairedCapacity


