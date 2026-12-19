-- Prove2me | solution 2 for PriorAgnosticAgg.known01_general_minimax
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:17:08.96939+00:00
-- url     : https://prove2.me/submissions/0e2668dd-1b83-4731-b4e2-4b3049f5a420

import Theorems.hex_1a.hex_e3.Thm_PriorAgnosticAgg_known01_general_minimax_marginals
universe u
open PriorAgnosticAgg

theorem solution :
    (∀ f : ℝ → ℝ → ℝ, ((1 / 4 : ℝ) : EReal)
        ≤ Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1 ∧ I.TwoSignals)) ∧
      Reg.{u} (fun _ _ => (1:ℝ) / 2) (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) = ((1 / 4 : ℝ) : EReal) := by
  obtain ⟨lower, attain⟩ := known01_general_minimax_marginals.{u}
  exact ⟨fun f => lower (fun _ _ => f), attain⟩
