-- Prove2me | solution 1 for PvsNP.round_trip_advances_input
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T23:45:47.718189+00:00
-- url     : https://prove2.me/submissions/384185f6-2b0c-4dc4-932a-1937f0ee6ce5

import Lean.Elab.Tactic.Omega
import Mathlib.Logic.Function.Iterate

set_option autoImplicit false

theorem solution (width input : ℕ) (positive : 0 < width)
    (tick : ℕ × ℕ × Bool → ℕ × ℕ × Bool)
    (towardFar : ∀ work pos, work < width → tick (work, pos, false) = (work + 1, pos + 1, false))
    (atFar : ∀ pos, tick (width, pos, false) = (width - 1, pos + 1, true))
    (towardNear : ∀ work pos, 0 < work → tick (work, pos, true) = (work - 1, pos + 1, true)) :
    tick^[2 * width] (0, input, false) = (0, input + 2 * width, true) := by
  have outbound (elapsed : ℕ) (within : elapsed ≤ width) :
      tick^[elapsed] (0, input, false) = (elapsed, input + elapsed, false) := by
    induction elapsed with
    | zero => simp
    | succ elapsed ih =>
      have before : elapsed < width := by omega
      rw [Function.iterate_succ_apply', ih (Nat.le_of_lt before), towardFar _ _ before]
      simp [Nat.add_assoc]
  have inbound (work pos elapsed : ℕ) (within : elapsed ≤ work) :
      tick^[elapsed] (work, pos, true) = (work - elapsed, pos + elapsed, true) := by
    induction elapsed with
    | zero => simp
    | succ elapsed ih =>
      have before : elapsed < work := by omega
      have moving : 0 < work - elapsed := by omega
      have subtract : work - elapsed - 1 = work - (elapsed + 1) := by omega
      rw [Function.iterate_succ_apply', ih (Nat.le_of_lt before), towardNear _ _ moving, subtract]
      simp [Nat.add_assoc]
  have steps : 2 * width = (width - 1) + (width + 1) := by omega
  rw [steps, Function.iterate_add_apply, Function.iterate_succ_apply', outbound width (Nat.le_refl width),
    atFar, inbound (width - 1) (input + width + 1) (width - 1) (Nat.le_refl _)]
  have advance : input + width + 1 + (width - 1) = input + (width - 1 + (width + 1)) := by omega
  simp [advance]
