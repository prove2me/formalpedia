-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.AppA.anchor_arcs_total
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:38:44.059135+00:00
-- url     : https://prove2.me/submissions/722a1241-fceb-4e01-b4d1-82e46a33dac0

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

set_option autoImplicit false

open Finset in
theorem solution (k d b : ℕ) (hd : 1 ≤ d) (hb : 1 ≤ b) :
    -- each cluster C_i receives, for each odd offset h = 2j+1 < 128, one anchor arc a_h → C_i of
    -- capacity b z_h - 1 with z_h = d + h; all other arcs into S = ⋃ C_i come from inside S.
    -- Summing over the k clusters gives exactly k A with W = Σ_h z_h and A = b W - c, c = 64.
    ((range k).sum fun _ => (range 64).sum fun j => b * (d + (2 * j + 1)) - 1) =
      k * (b * ((range 64).sum fun j => d + (2 * j + 1)) - 64) ∧
    -- and each anchor arc has positive capacity
    (∀ j < 64, 1 ≤ b * (d + (2 * j + 1)) - 1) := by
  have hpos : ∀ j, 1 ≤ b * (d + (2 * j + 1)) := fun j => by
    have : 1 ≤ d + (2 * j + 1) := by omega
    calc 1 = 1 * 1 := rfl
      _ ≤ b * (d + (2 * j + 1)) := Nat.mul_le_mul hb this
  have hinner : ((range 64).sum fun j => b * (d + (2 * j + 1)) - 1) =
      b * ((range 64).sum fun j => d + (2 * j + 1)) - 64 := by
    rw [sum_tsub_distrib _ (fun j _ => hpos j), ← mul_sum]
    simp
  refine ⟨?_, ?_⟩
  · rw [sum_const, card_range, smul_eq_mul, hinner]
  · intro j _
    have h1 : 2 ≤ b * (d + (2 * j + 1)) := by
      have : 2 ≤ d + (2 * j + 1) := by omega
      calc 2 = 1 * 2 := rfl
        _ ≤ b * (d + (2 * j + 1)) := Nat.mul_le_mul hb this
    omega
