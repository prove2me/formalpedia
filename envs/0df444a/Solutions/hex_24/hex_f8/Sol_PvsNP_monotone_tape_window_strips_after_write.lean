-- Prove2me | solution 1 for PvsNP.monotone_tape_window_strips_after_write
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T17:25:50.715385+00:00
-- url     : https://prove2.me/submissions/40a5f333-2341-4a64-8f91-8b9dc51c1bc7

import Mathlib

set_option autoImplicit false

namespace PvsNP.MonotoneTapeWindows

variable {Symbol : Type*}

def writeAt (tape : ℤ → Symbol) (p : ℤ) (letter : Option Symbol) : ℤ → Symbol :=
  match letter with
  | none => tape
  | some value => Function.update tape p value

theorem writeAt_other (tape : ℤ → Symbol) (p a : ℤ) (different : a ≠ p)
    (letter : Option Symbol) : writeAt tape p letter a = tape a := by
  cases letter <;> simp [writeAt, Function.update_of_ne different]

def contentAt (initial : ℤ → Symbol) (head : ℕ → ℤ) (letter : ℕ → Option Symbol)
    (time : ℕ) : ℤ → Symbol :=
  (List.range time).foldl (fun store j => writeAt store (head j) (letter j)) initial

theorem contentAt_succ (initial : ℤ → Symbol) (head : ℕ → ℤ)
    (letter : ℕ → Option Symbol) (t : ℕ) :
    contentAt initial head letter (t + 1) = writeAt (contentAt initial head letter t) (head t) (letter t) := by
  simp only [contentAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- A point beyond the current right edge has not been visited by an earlier
head, including any allowed stops and reversals inside the moving window. -/
theorem fresh_ahead_of_monotone_window (initial : ℤ → Symbol)
    (head center : ℕ → ℤ) (letter : ℕ → Option Symbol) (radius : ℤ)
    (monotone : Monotone center) (bounded : ∀ t, head t ≤ center t + radius)
    (t : ℕ) (address : ℤ) (ahead : center t + radius < address) :
    contentAt initial head letter t address = initial address := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have increases : center t ≤ center (t + 1) := monotone (Nat.le_succ t)
      have earlier : center t + radius < address := by omega
      have different : address ≠ head t := by
        have headBound := bounded t
        omega
      rw [contentAt_succ, writeAt_other _ _ _ different, ih earlier]

/-- Once a point lies left of the current window, every later time has its
same value. The write schedule and written values may be data dependent. -/
theorem retired_behind_monotone_window (initial : ℤ → Symbol)
    (head center : ℕ → ℤ) (letter : ℕ → Option Symbol) (radius : ℤ)
    (monotone : Monotone center) (bounded : ∀ t, center t - radius ≤ head t)
    (t u : ℕ) (ordered : t ≤ u) (address : ℤ) (behind : address < center t - radius) :
    contentAt initial head letter u address = contentAt initial head letter t address := by
  induction ordered with
  | refl => rfl
  | @step u lower ih =>
      have increases := monotone lower
      have headBound := bounded u
      have different : address ≠ head u := by omega
      rw [contentAt_succ, writeAt_other _ _ _ different, ih]

/-- The entire entering strip is fresh even after the write, and the
entire departing strip has its final contents. -/
theorem window_boundary_strips_after_write (initial : ℤ → Symbol)
    (head center : ℕ → ℤ) (letter : ℕ → Option Symbol) (radius : ℤ)
    (monotone : Monotone center)
    (lo : ∀ t, center t - radius ≤ head t) (hi : ∀ t, head t ≤ center t + radius)
    (t : ℕ) :
    (∀ a, center t + radius < a → contentAt initial head letter (t + 1) a = initial a) ∧
    (∀ a < center (t + 1) - radius, ∀ u ≥ t + 1,
      contentAt initial head letter u a = contentAt initial head letter (t + 1) a) := by
  constructor
  · intro address ahead
    rw [contentAt_succ, writeAt_other _ _ _ (by have := hi t; omega)]
    exact fresh_ahead_of_monotone_window initial head center letter radius monotone hi t _ ahead
  · intro address behind u later
    exact retired_behind_monotone_window initial head center letter radius monotone lo
      (t + 1) u later address behind

/-- When the center advances by one, the entering and departing strips
each have just one cell. -/
theorem one_step_window_boundaries (initial : ℤ → Symbol)
    (head center : ℕ → ℤ) (letter : ℕ → Option Symbol) (radius : ℤ)
    (monotone : Monotone center)
    (lo : ∀ t, center t - radius ≤ head t) (hi : ∀ t, head t ≤ center t + radius)
    (t : ℕ) (advance : center (t + 1) = center t + 1) :
    contentAt initial head letter (t + 1) (center t + radius + 1) =
      initial (center t + radius + 1) ∧
    ∀ u ≥ t + 1,
      contentAt initial head letter u (center t - radius) =
        contentAt initial head letter (t + 1) (center t - radius) := by
  obtain ⟨enter, leave⟩ := window_boundary_strips_after_write initial head center letter radius monotone lo hi t
  exact ⟨enter _ (by omega), leave _ (by omega)⟩

end PvsNP.MonotoneTapeWindows

theorem solution {Symbol : Type} (initial : ℤ → Symbol)
    (head center : ℕ → ℤ) (letter : ℕ → Option Symbol) (radius : ℤ)
    (monotone : Monotone center)
    (lo : ∀ t, center t - radius ≤ head t) (hi : ∀ t, head t ≤ center t + radius)
    (t : ℕ) :
    let content := fun u => (List.range u).foldl (fun store j =>
      match letter j with
      | none => store
      | some value => Function.update store (head j) value) initial
    (∀ a, center t + radius < a → content (t + 1) a = initial a) ∧
    (∀ a < center (t + 1) - radius, ∀ u ≥ t + 1, content u a = content (t + 1) a) := by
  exact PvsNP.MonotoneTapeWindows.window_boundary_strips_after_write initial head center letter radius monotone lo hi t
