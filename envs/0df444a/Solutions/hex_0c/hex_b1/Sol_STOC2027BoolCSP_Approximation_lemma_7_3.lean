-- Prove2me | solution 1 for STOC2027BoolCSP.Approximation.lemma_7_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:56:09.612132+00:00
-- url     : https://prove2.me/submissions/e4268e09-9b94-49c3-962b-84a952c470f4

import Theorems.hex_5d.hex_2a.Thm_STOC2027BoolCSP_Approximation_lemma_7_3_sampler_coupling
import Theorems.hex_8d.hex_8f.Thm_STOC2027BoolCSP_Approximation_lemma_7_3_sampler_machine

open MeasureTheory ProbabilityTheory STOC2027BoolCSP.Approximation

theorem solution :
    ∃ (Mach : CoinMachine) (P : Polynomial ℕ), ∀ b : ℕ, 2 ≤ b →
      ∃ out : (Fin b → Bool) → ℚ,
        (∀ s : Fin b → Bool,
          Mach.HaltsWithin (unaryCode b) (List.ofFn s) (P.eval b) (ratCode (out s))) ∧
        ∃ π : Measure (ℝ × ℝ), IsProbabilityMeasure π ∧
          π.map Prod.fst = gaussianReal 0 1 ∧ π.map Prod.snd = seedLaw b out ∧
          Integrable (fun p : ℝ × ℝ => |p.1 - p.2|) π ∧
          ∫ p, |p.1 - p.2| ∂π ≤ 20 * Real.sqrt b * (2 : ℝ) ^ (-(b : ℤ)) ∧
          ∀ N : ℕ,
            (Measure.pi fun _ : Fin N => π).map (fun ω j => (ω j).1) =
                Measure.pi (fun _ : Fin N => gaussianReal 0 1) ∧
            (Measure.pi fun _ : Fin N => π).map (fun ω j => (ω j).2) =
                Measure.pi (fun _ : Fin N => seedLaw b out) ∧
            ∀ j : Fin N, ∫ ω, |(ω j).1 - (ω j).2| ∂(Measure.pi fun _ : Fin N => π) ≤
                20 * Real.sqrt b * (2 : ℝ) ^ (-(b : ℤ)) := by
  obtain ⟨Mach, P, hM⟩ := lemma_7_3_sampler_machine
  exact ⟨Mach, P, fun b hb => ⟨Sampler.sampleOut b, hM b hb, lemma_7_3_sampler_coupling b hb⟩⟩
