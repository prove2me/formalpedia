-- Prove2me | solution 1 for PvsNP.a_periodic_initial_causal_cone_suffices_for_a_cycle_query
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T19:18:57.750243+00:00
-- url     : https://prove2.me/submissions/12fed679-6e58-4964-b747-b9f6a3ff9c90

import Mathlib

set_option autoImplicit false

namespace PvsNP.LocalPeriodicCone

variable {Slot Symbol : Type*}

def lineRows (offset : ℕ → Slot → ℤ) (rule : ℕ → (Slot → Symbol) → Symbol)
    (start : ℤ → Symbol) : ℕ → ℤ → Symbol
  | 0 => start
  | t + 1 => fun a => rule t (fun k => lineRows offset rule start t (a + offset t k))

def cycleRows (p : ℕ) (offset : ℕ → Slot → ℤ) (rule : ℕ → (Slot → Symbol) → Symbol)
    (start : ZMod p → Symbol) : ℕ → ZMod p → Symbol
  | 0 => start
  | t + 1 => fun a => rule t (fun k => cycleRows p offset rule start t (a + (offset t k : ZMod p)))

/-- Agreement on the initial backward light cone suffices to compare a
single future observation. The two initial tapes are arbitrary elsewhere. -/
theorem cone_agreement (offset : ℕ → Slot → ℤ) (rule : ℕ → (Slot → Symbol) → Symbol)
    (first second : ℤ → Symbol) (radius : ℕ)
    (localOffsets : ∀ t k, -(radius : ℤ) ≤ offset t k ∧ offset t k ≤ radius)
    (time : ℕ) (point : ℤ)
    (inside : ∀ a, point - (radius : ℤ) * time ≤ a →
      a ≤ point + (radius : ℤ) * time → first a = second a) :
    lineRows offset rule first time point = lineRows offset rule second time point := by
  induction time generalizing point with
  | zero =>
    exact inside point (by simp) (by simp)
  | succ t ih =>
    apply congrArg (rule t)
    funext k
    apply ih
    intro a lo hi
    rcases localOffsets t k with ⟨minimum, maximum⟩
    apply inside a
    · simp only [Nat.cast_succ, mul_add, mul_one]
      linarith
    · simp only [Nat.cast_succ, mul_add, mul_one]
      linarith

theorem cycle_lifts_line (p : ℕ) (offset : ℕ → Slot → ℤ)
    (rule : ℕ → (Slot → Symbol) → Symbol) (pattern : ZMod p → Symbol)
    (time : ℕ) (point : ℤ) :
    lineRows offset rule (fun a => pattern (a : ZMod p)) time point =
      cycleRows p offset rule pattern time (point : ZMod p) := by
  induction time generalizing point with
  | zero => rfl
  | succ t ih =>
    apply congrArg (rule t)
    funext k
    rw [ih, Int.cast_add]

/-- To answer a single query, only the initial cone has to match the
periodic template. Its other cells require no periodicity hypothesis. -/
theorem query_of_periodic_cone (p : ℕ) (offset : ℕ → Slot → ℤ)
    (rule : ℕ → (Slot → Symbol) → Symbol)
    (start : ℤ → Symbol) (pattern : ZMod p → Symbol) (radius : ℕ)
    (localOffsets : ∀ t k, -(radius : ℤ) ≤ offset t k ∧ offset t k ≤ radius)
    (time : ℕ) (point : ℤ)
    (inside : ∀ a, point - (radius : ℤ) * time ≤ a →
      a ≤ point + (radius : ℤ) * time → start a = pattern (a : ZMod p)) :
    lineRows offset rule start time point = cycleRows p offset rule pattern time (point : ZMod p) := by
  exact (cone_agreement offset rule start (fun a => pattern (a : ZMod p)) radius
    localOffsets time point inside).trans (cycle_lifts_line p offset rule pattern time point)

theorem periodic_query_of_recurrences (p : ℕ) (offset : ℕ → Slot → ℤ)
    (rule : ℕ → (Slot → Symbol) → Symbol)
    (line : ℕ → ℤ → Symbol) (cycle : ℕ → ZMod p → Symbol) (radius : ℕ)
    (lineStep : ∀ t a, line (t + 1) a = rule t (fun k => line t (a + offset t k)))
    (cycleStep : ∀ t a, cycle (t + 1) a = rule t (fun k => cycle t (a + (offset t k : ZMod p))))
    (localOffsets : ∀ t k, -(radius : ℤ) ≤ offset t k ∧ offset t k ≤ radius)
    (time : ℕ) (point : ℤ)
    (inside : ∀ a, point - (radius : ℤ) * time ≤ a →
      a ≤ point + (radius : ℤ) * time → line 0 a = cycle 0 (a : ZMod p)) :
    line time point = cycle time (point : ZMod p) := by
  have liftLine : ∀ t a, line t a = lineRows offset rule (line 0) t a := by
    intro t
    induction t with
    | zero => intro a; rfl
    | succ t ih =>
      intro a
      rw [lineStep]
      apply congrArg (rule t)
      funext k
      exact ih _
  have liftCycle : ∀ t a, cycle t a = cycleRows p offset rule (cycle 0) t a := by
    intro t
    induction t with
    | zero => intro a; rfl
    | succ t ih =>
      intro a
      rw [cycleStep]
      apply congrArg (rule t)
      funext k
      exact ih _
  rw [liftLine time point, liftCycle time (point : ZMod p)]
  exact query_of_periodic_cone p offset rule (line 0) (cycle 0) radius localOffsets time point inside

end PvsNP.LocalPeriodicCone

theorem solution {Slot Symbol : Type} (p : ℕ) (offset : ℕ → Slot → ℤ)
    (rule : ℕ → (Slot → Symbol) → Symbol)
    (line : ℕ → ℤ → Symbol) (cycle : ℕ → ZMod p → Symbol) (radius : ℕ)
    (lineStep : ∀ t a, line (t + 1) a = rule t (fun k => line t (a + offset t k)))
    (cycleStep : ∀ t a, cycle (t + 1) a = rule t (fun k => cycle t (a + (offset t k : ZMod p))))
    (localOffsets : ∀ t k, -(radius : ℤ) ≤ offset t k ∧ offset t k ≤ radius)
    (time : ℕ) (point : ℤ)
    (inside : ∀ a, point - (radius : ℤ) * time ≤ a →
      a ≤ point + (radius : ℤ) * time → line 0 a = cycle 0 (a : ZMod p)) :
    line time point = cycle time (point : ZMod p) := by
  exact PvsNP.LocalPeriodicCone.periodic_query_of_recurrences p offset rule line cycle radius
    lineStep cycleStep localOffsets time point inside
