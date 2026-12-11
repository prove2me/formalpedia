-- Prove2me | solution 1 for SpecialFunctionMonotonicity.wallis_lower_monotone_step
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T22:10:28.195415+00:00
-- url     : https://prove2.me/submissions/16c7a170-9346-477e-a265-9569febc7440

import Mathlib
import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K

open SpecialFunctionMonotonicity
theorem solution :
    ∀ n : Nat,
      0 < oddDF n ∧
      0 < evenDF n ∧
      (4 * n + 5) * (2 * n + 1) ^ 2 = (4 * n + 1) * (2 * n + 2) ^ 2 + 1 ∧
      (4 * n + 1) * (oddDF n) ^ 2 * (evenDF (n + 1)) ^ 2
        < (4 * (n + 1) + 1) * (oddDF (n + 1)) ^ 2 * (evenDF n) ^ 2 := by
  have ho : ∀ n, 0 < oddDF n := by
    intro n; induction n with
    | zero => simp [oddDF]
    | succ n ih => simp only [oddDF]; positivity
  have he : ∀ n, 0 < evenDF n := by
    intro n; induction n with
    | zero => simp [evenDF]
    | succ n ih => simp only [evenDF]; positivity
  intro n
  have hid : (4 * n + 5) * (2 * n + 1) ^ 2 = (4 * n + 1) * (2 * n + 2) ^ 2 + 1 := by ring
  refine ⟨ho n, he n, hid, ?_⟩
  simp only [oddDF, evenDF]
  have hp : 0 < (oddDF n * evenDF n) ^ 2 := by have := ho n; have := he n; positivity
  have : (4 * (n + 1) + 1) * (oddDF n * (2 * n + 1)) ^ 2 * evenDF n ^ 2
      = ((4 * n + 1) * (2 * n + 2) ^ 2 + 1) * (oddDF n * evenDF n) ^ 2 := by
    rw [← hid]; ring
  rw [this]
  have e : (4 * n + 1) * oddDF n ^ 2 * (evenDF n * (2 * n + 2)) ^ 2
      = ((4 * n + 1) * (2 * n + 2) ^ 2) * (oddDF n * evenDF n) ^ 2 := by ring
  rw [e]
  nlinarith
