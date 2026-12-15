-- Prove2me | solution 1 for YangMills.RGRedTeam.diagonal_decimate_bound
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T10:19:48.905182+00:00
-- url     : https://prove2.me/submissions/00164182-4f9f-4acf-b8f1-eca7b36a4447

import Definitions.hex_5a.hex_34.Def_RGTransferCore_Defs
open scoped BigOperators ComplexConjugate ComplexOrder
open Filter Topology Set MeasureTheory
open YangMills.RGRedTeam

theorem solution {C Δ c r l s : ℝ}
    (hbound : ∀ n : ℕ, diagonal c l n ≤
      C * Real.exp (-Δ * (s * (n : ℝ)))) (n : ℕ) :
    diagonal (r * c) (l * l) n ≤
      (r ^ 2 * C) * Real.exp (-Δ * ((2 * s) * (n : ℝ))) := by
  rw [diagonal_decimate]
  have h := mul_le_mul_of_nonneg_left (hbound (2 * n)) (sq_nonneg r)
  have he : -Δ * (s * (((2 * n : ℕ) : ℝ))) = -Δ * ((2 * s) * (n : ℝ)) := by
    push_cast
    ring
  rw [he] at h
  simpa only [mul_assoc] using h
