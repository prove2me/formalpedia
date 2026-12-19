-- Prove2me | solution 1 for AutobidInapprox.label_cover_welfare_soundness_arith
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:25:54.086046+00:00
-- url     : https://prove2.me/submissions/8b566615-d04f-4066-bfab-d4c293e00298

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

theorem solution (δ ε γ : ℝ) (hδ : 0 < δ) (hε : 0 < ε)
    (nV nE s : ℕ) (M K η S : ℝ) (hM : M = (1 + ε) / δ)
    (hη : η * (nV * (s * M + K) + 5 * nE * s) ≤ δ * nE) (hS : S ≤ δ * nE) :
    η * (nV * (s * M + K) + 5 * nE * s) + (1 + ε) * nE + S + γ * nE + nE * (1 + ε) / M
      ≤ 3 * δ * nE + γ * nE + (1 + ε) * nE := by
  have hM' : (nE : ℝ) * (1 + ε) / M = δ * nE := by
    rw [hM]; field_simp
  rw [hM']
  linarith
