-- Prove2me | solution 1 for Erdos528.f_le_two_mul
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:33:38.958476+00:00
-- url     : https://prove2.me/submissions/8b70888f-cb1b-4a8f-904c-a31973b37b3e

import Mathlib
import Definitions.hex_93.hex_b5.Def_E528_Basic
import Theorems.hex_a7.hex_8f.Thm_Erdos528_f_succ_succ_le

section
open Finset Filter Topology

namespace Erdos528

variable {k : ℕ}

section Cut

variable {m n : ℕ}

end Cut

theorem f_one_le (k : ℕ) : f 1 k ≤ 2 * k := by
  calc f 1 k ≤ (univ : Finset (Fin 1 → Step k)).card := card_le_card (filter_subset _ _)
    _ = 2 * k := by simp [mul_comm]

/-- `f(n + 1, k) ≤ 2k (2k - 1)ⁿ`. -/
theorem f_succ_le (n k : ℕ) : f (n + 1) k ≤ 2 * k * (2 * k - 1) ^ n := by
  induction n with
  | zero => simpa using f_one_le k
  | succ n ih =>
    calc f (n + 2) k ≤ (2 * k - 1) * f (n + 1) k := f_succ_succ_le n k
      _ ≤ (2 * k - 1) * (2 * k * (2 * k - 1) ^ n) := Nat.mul_le_mul_left _ ih
      _ = 2 * k * (2 * k - 1) ^ (n + 1) := by ring

section Bridges

end Bridges

end Erdos528
end

open Finset Filter Topology
open Erdos528
variable {k : ℕ}
theorem solution (n : ℕ) (hk : 1 ≤ k) : f n k ≤ 2 * (2 * k - 1) ^ n := by
  cases n with
  | zero =>
    calc f 0 k ≤ (univ : Finset (Fin 0 → Step k)).card := card_le_card (filter_subset _ _)
      _ ≤ 2 * (2 * k - 1) ^ 0 := by simp
  | succ n =>
    calc f (n + 1) k ≤ 2 * k * (2 * k - 1) ^ n := f_succ_le n k
      _ ≤ 2 * (2 * k - 1) * (2 * k - 1) ^ n := by
          apply Nat.mul_le_mul_right; omega
      _ = 2 * (2 * k - 1) ^ (n + 1) := by ring
