-- Prove2me | solution 1 for Zhang2026SptLpt.G_eq_ceil
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-13T15:07:42.182131+00:00
-- url     : https://prove2.me/submissions/fa0d9b30-c1fa-4802-8e0b-599e6197c221

import Definitions.hex_1f.hex_8f.Def_Zhang2026SptLpt_Defs
import Mathlib
open Zhang2026SptLpt

open Finset Filter Topology

theorem solution (r q : ℕ) (hr : 1 ≤ r) :
    G r q = ∑ t ∈ Icc 1 q, ⌈(t : ℚ) / r⌉₊ := by
  unfold G
  apply Finset.sum_congr rfl
  intro t _
  have hr0 : (0:ℚ) < r := by exact_mod_cast hr
  apply le_antisymm
  · set c := ⌈(t : ℚ) / r⌉₊ with hc
    have h1 : (t : ℚ) / r ≤ c := Nat.le_ceil _
    have h2 : (t : ℚ) ≤ c * r := by rwa [div_le_iff₀ hr0] at h1
    have h3 : t ≤ c * r := by exact_mod_cast h2
    have : (t + r - 1) / r < c + 1 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      rw [Nat.add_mul, one_mul]; omega
    omega
  · rw [Nat.ceil_le, div_le_iff₀ hr0]
    have h := Nat.div_add_mod (t + r - 1) r
    have hm := Nat.mod_lt (t + r - 1) (show r > 0 by omega)
    have : t ≤ (t + r - 1) / r * r := by
      have := Nat.mul_comm r ((t + r - 1) / r); omega
    exact_mod_cast this


