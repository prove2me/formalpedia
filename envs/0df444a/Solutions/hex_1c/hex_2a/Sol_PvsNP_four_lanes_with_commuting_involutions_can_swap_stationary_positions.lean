-- Prove2me | solution 1 for PvsNP.four_lanes_with_commuting_involutions_can_swap_stationary_positions
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T20:21:07.899954+00:00
-- url     : https://prove2.me/submissions/679fa939-c765-496b-ada8-7823df6e2af4

import Mathlib

namespace PvsNP.TwoGroupSwapTransport

open Function

inductive Lane
  | rest
  | right
  | left
  | spare
  deriving DecidableEq

instance : Fintype Lane where
  elems := {.rest, .right, .left, .spare}
  complete x := by cases x <;> simp

def east : Lane → Lane
  | .rest => .right
  | .right => .rest
  | .left => .spare
  | .spare => .left

def west : Lane → Lane
  | .rest => .left
  | .left => .rest
  | .right => .spare
  | .spare => .right

theorem toggles (lane : Lane) :
    east (east lane) = lane ∧ west (west lane) = lane ∧ east (west lane) = west (east lane) := by
  cases lane <;> decide

def velocity : Lane → ℤ
  | .rest | .spare => 0
  | .right => 1
  | .left => -1

abbrev Packet := ℤ × Lane

def move (p : Packet) : Packet := (p.1 + velocity p.2, p.2)

def launch (a b : ℤ) (p : Packet) : Packet :=
  move (p.1, if p.1 = a then east p.2 else if p.1 = b then west p.2 else p.2)

def dock (a b : ℤ) (p : Packet) : Packet :=
  move (p.1, if p.1 = b then east p.2 else if p.1 = a then west p.2 else p.2)

theorem traverse (n : ℕ) (p : Packet) : (move^[n]) p = (p.1 + n * velocity p.2, p.2) := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply, ih]
      simp only [move, Nat.cast_succ]
      congr 1
      ring

/-- Resting packets at a and b trade places, and every other resting packet stays put. -/
theorem two_group_swaps_resting_positions (a b x : ℤ) (ordered : a < b) :
    dock a b ((move^[(b - a).toNat - 1]) (launch a b (x, Lane.rest))) =
      (if x = a then b else if x = b then a else x, Lane.rest) := by
  have elapsed : (((b - a).toNat - 1 : ℕ) : ℤ) = b - a - 1 := by omega
  by_cases origin : x = a
  · subst x
    have started : launch a b (a, Lane.rest) = (a + 1, Lane.right) := by
      simp [launch, east, move, velocity]
    rw [started, traverse]
    change dock a b (a + 1 + (((b - a).toNat - 1 : ℕ) : ℤ) * 1, Lane.right) = _
    rw [elapsed, show a + 1 + (b - a - 1) * 1 = b by ring]
    simp [dock, east, move, velocity]
  · by_cases destination : x = b
    · subst x
      have started : launch a b (b, Lane.rest) = (b + (-1), Lane.left) := by
        simp [launch, origin, west, move, velocity]
      rw [started, traverse]
      change dock a b (b + (-1) + (((b - a).toNat - 1 : ℕ) : ℤ) * (-1), Lane.left) = _
      rw [elapsed, show b + (-1) + (b - a - 1) * (-1) = a by ring]
      simp [dock, ne_of_lt ordered, origin, west, move, velocity]
    · simp [launch, origin, destination, move, velocity, traverse, dock]

end PvsNP.TwoGroupSwapTransport

open PvsNP.TwoGroupSwapTransport

theorem solution :
    ∃ (Lane : Type) (finite : Fintype Lane) (rest : Lane)
      (east west : Lane → Lane) (velocity : Lane → ℤ),
      @Fintype.card Lane finite = 4 ∧
      (∀ l, east (east l) = l ∧ west (west l) = l ∧ east (west l) = west (east l)) ∧
      (∀ l, -1 ≤ velocity l ∧ velocity l ≤ 1) ∧
      let move := fun p : ℤ × Lane => (p.1 + velocity p.2, p.2)
      let launch := fun (a b : ℤ) (p : ℤ × Lane) =>
        move (p.1, if p.1 = a then east p.2 else if p.1 = b then west p.2 else p.2)
      let dock := fun (a b : ℤ) (p : ℤ × Lane) =>
        move (p.1, if p.1 = b then east p.2 else if p.1 = a then west p.2 else p.2)
      ∀ a b x : ℤ, a < b →
        dock a b ((move^[(b - a).toNat - 1]) (launch a b (x, rest))) =
          (if x = a then b else if x = b then a else x, rest) := by
  exact ⟨Lane, inferInstance, Lane.rest, east, west, velocity, by decide, toggles,
    (fun l => by cases l <;> decide), two_group_swaps_resting_positions⟩
