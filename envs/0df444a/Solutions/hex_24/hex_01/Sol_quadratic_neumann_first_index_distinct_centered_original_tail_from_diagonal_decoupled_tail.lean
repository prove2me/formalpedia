-- Prove2me | solution 1 for quadratic_neumann_first_index_distinct_centered_original_tail_from_diagonal_decoupled_tail
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-06-14T02:32:35.431561+00:00
-- url     : https://prove2.me/submissions/1fe55271-977b-4b9f-8ed2-e303ecfa6147

import Theorems.hex_0d.hex_b1.Thm_quadratic_neumann_first_index_distinct_centered_diagonal_decoupled_equals_original
import Theorems.hex_fd.hex_7a.Thm_bernoulli_event_probability_mono
import Definitions.hex_a8.hex_5b.Def_matrix_completion_neumann

open MatrixCompletion


open MatrixCompletion

/-- Prove the original-tail transfer for the centered `ω₁ ≠ ω₂ = ω₃`
quadratic term from the diagonal-coupling identity and event monotonicity. -/
theorem solution
    {n₁ n₂ r : Nat} {M : Matrix (Fin n₁) (Fin n₂) ℝ}
    (S : SVD M r) (p bound lower : ℝ) :
    0 ≤ p → p ≤ 1 →
    bernoulliEventProb p
        (fun Omega =>
          spectralNorm
            (quadraticNeumannFirstIndexDistinctCenteredDecoupledContribution
              Omega Omega S p) ≤ bound) ≥ lower →
    bernoulliEventProb p
        (fun Omega =>
          spectralNorm
            (quadraticNeumannFirstIndexDistinctCenteredContribution Omega S p) ≤
            bound) ≥ lower := by
  intro hp0 hp1 hDiagProb
  have hMono :
      bernoulliEventProb p
          (fun Omega =>
            spectralNorm
              (quadraticNeumannFirstIndexDistinctCenteredDecoupledContribution
                Omega Omega S p) ≤ bound) ≤
        bernoulliEventProb p
          (fun Omega =>
            spectralNorm
              (quadraticNeumannFirstIndexDistinctCenteredContribution Omega S p) ≤
              bound) :=
    bernoulli_event_probability_mono p
      (fun Omega =>
        spectralNorm
          (quadraticNeumannFirstIndexDistinctCenteredDecoupledContribution
            Omega Omega S p) ≤ bound)
      (fun Omega =>
        spectralNorm
          (quadraticNeumannFirstIndexDistinctCenteredContribution Omega S p) ≤
          bound)
      hp0 hp1
      (by
        intro Omega hOmega
        simpa
          [quadratic_neumann_first_index_distinct_centered_diagonal_decoupled_equals_original
            Omega S p] using hOmega)
  linarith
