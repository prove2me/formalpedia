-- Prove2me | solution 1 for BreakingSample.PolicyEval.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-12-05T18:04:26.028911+00:00
-- url     : https://prove2.me/submissions/cb4b3c12-adf3-4fe5-81b4-19dab35994ef

import Theorems.hex_b3.hex_98.Thm_BreakingSample_Conservative_lemma_1

open Matrix

/-- Lemma 1 of the Conservative mission has the same statement, with `Nonempty A` as an instance
binder; `IsDiscountedMDP` contains `Nonempty A`, so it supplies the instance. -/
theorem solution {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (P : S → A → S → ℝ) (r : S → A → ℝ) (γ : ℝ) (hM : BreakingSample.Perturbed.IsDiscountedMDP P r γ)
    (π : S → A) (δ : ℝ) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (N : ℕ) :
    let L : ℝ := Real.log (4 * (Fintype.card S : ℝ) * Real.log (Real.exp 1 / (1 - γ)) / δ)
    32 * Real.exp 1 ^ 2 / (1 - γ) * L ≤ (N : ℝ) →
    BreakingSample.Perturbed.sampleProb P N (fun x =>
      ¬ (‖fun s => BreakingSample.Perturbed.value (BreakingSample.Perturbed.empKernel x) r γ π s - BreakingSample.Perturbed.value P r γ π s‖
            ≤ 4 * γ * Real.sqrt (2 * L / N)
                * ‖BreakingSample.Perturbed.resolvent P γ π *ᵥ (fun s => Real.sqrt (BreakingSample.Perturbed.varPi P π (BreakingSample.Perturbed.value P r γ π) s))‖
              + 2 * γ * L / ((1 - γ) * N) * ‖BreakingSample.Perturbed.value P r γ π‖ ∧
         4 * γ * Real.sqrt (2 * L / N)
                * ‖BreakingSample.Perturbed.resolvent P γ π *ᵥ (fun s => Real.sqrt (BreakingSample.Perturbed.varPi P π (BreakingSample.Perturbed.value P r γ π) s))‖
              + 2 * γ * L / ((1 - γ) * N) * ‖BreakingSample.Perturbed.value P r γ π‖
            ≤ 6 * Real.sqrt (2 * L / (N * (1 - γ) ^ 3)))) ≤ δ := by
  haveI : Nonempty A := hM.2.2.2.2.2
  exact BreakingSample.Conservative.lemma_1 P r γ hM π δ hδ₀ hδ₁ N
