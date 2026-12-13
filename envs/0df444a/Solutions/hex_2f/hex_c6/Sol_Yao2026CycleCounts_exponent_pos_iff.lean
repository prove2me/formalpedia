-- Prove2me | solution 1 for Yao2026CycleCounts.exponent_pos_iff
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-13T15:17:43.304353+00:00
-- url     : https://prove2.me/submissions/0cc042e0-f565-40c2-a410-7a481cba1ccb

import Definitions.hex_d5.hex_2b.Def_Yao2026CycleCounts_Defs
import Mathlib
open Yao2026CycleCounts

open Finset Filter Topology

theorem solution {k : ℕ} (hk : 1 ≤ k) (α : ℝ) :
    0 < 1 - (k : ℝ) * (1 - α) ↔ alphaK k < α := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  unfold alphaK
  constructor
  · intro h
    have : 1 / (k:ℝ) > 1 - α := by rw [gt_iff_lt, lt_div_iff₀ hk0]; linarith
    linarith
  · intro h
    have : 1 - α < 1 / (k:ℝ) := by linarith
    rw [lt_div_iff₀ hk0] at this; linarith


