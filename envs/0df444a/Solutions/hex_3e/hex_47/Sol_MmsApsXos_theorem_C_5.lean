-- Prove2me | solution 1 for MmsApsXos.theorem_C_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:35:21.238305+00:00
-- url     : https://prove2.me/submissions/08ebedc4-ce00-4206-99df-00b332a81ec4

import Theorems.hex_bd.hex_00.Thm_MmsApsXos_theorem_F_1
open MmsApsXos
theorem solution (ρ : ℝ)
    (hρ : 2 * (12 * ρ - 3) * Real.log (3 * ρ) = (1 - 3 * ρ) * (3 * Real.log 3 - 4))
    (hρ3 : ρ < 1 / 3) (α : ℝ) (hα : 3 / 11 ≤ α) (hαρ : α < ρ)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hε0 : Filter.Tendsto ε Filter.atTop (nhds 0)) (hδ0 : Filter.Tendsto δ Filter.atTop (nhds 0)) :
    ∃ nα : ℕ, ∀ n : ℕ, nα ≤ n → α + (ρ - α) / 2 ≤ gammaF α n (1 - δ n) (ε n) n - ε n := by
  obtain ⟨N,hN⟩ := theorem_F_1 ρ hρ hρ3 α hα hαρ ((ρ-α)/2) (by linarith) (by linarith) ε δ hε hδ hε0 hδ0
  exact ⟨N,fun n hn => hN n hn n le_rfl⟩
