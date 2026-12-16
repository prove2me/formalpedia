-- Prove2me | solution 1 for CuiWangWei2026.lb_identity
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T00:34:17.315848+00:00
-- url     : https://prove2.me/submissions/3bbd6c5f-5413-4af7-872c-d958515deaf7

import Definitions.hex_c6.hex_bc.Def_CuiWangWei2026_Defs
import Mathlib
open CuiWangWei2026

open Finset

theorem solution (k : ℕ) : (k - k / 2) * (k / 2 + 1) = (k + 1) ^ 2 / 4 := by
  obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' k
  · have h1 : 2 * t / 2 = t := by omega
    have h2 : 2 * t - t = t := by omega
    rw [h1, h2]
    have : (2*t+1)^2 = 1 + 4*(t*(t+1)) := by ring
    rw [this]; omega
  · have h1 : (2 * t + 1) / 2 = t := by omega
    have h2 : 2 * t + 1 - t = t + 1 := by omega
    rw [h1, h2]
    have : (2*t+1+1)^2 = 4*((t+1)*(t+1)) := by ring
    rw [this]; omega


