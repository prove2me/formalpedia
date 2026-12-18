-- Prove2me | solution 1 for InfoPotentialQIC.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:55:29.633561+00:00
-- url     : https://prove2.me/submissions/dc7b7fd5-ad0a-4be0-9bb9-1f768680b5b7

import Mathlib
import Definitions.hex_57.hex_1e.Def_InfoPotentialQIC_AND
import Theorems.hex_1a.hex_88.Thm_InfoPotentialQIC_corollary_3_7

open Matrix ComplexConjugate
open scoped ComplexOrder Kronecker

open InfoPotentialQIC

theorem mu0_isDist : IsDist mu0 := by
  refine ⟨fun xy => ?_, ?_⟩
  · unfold mu0
    split_ifs <;> norm_num
  · simp [mu0, Fintype.sum_prod_type]
    norm_num

theorem alphaAND_isPosDefDensity : IsPosDefDensity alphaAND := by
  refine ⟨?_, ?_⟩
  · unfold alphaAND
    apply Matrix.PosDef.diagonal
    intro b
    cases b <;> simp <;> norm_num
  · simp [alphaAND, Matrix.trace_diagonal]
    norm_num

theorem solution :
    ∃ C1 : ℝ, 0 < C1 ∧
      ∀ (r : ℕ) (ε : ℝ), ε ≤ 1 / 3 → ∀ P : SafeProtocol Bool Bool Bool, P.IsValid →
        P.numMessages ≤ r → P.ComputesWithin AND ε →
          0 ≤ P.aliceIncrementSum alphaAND mu0 ∧
            P.aliceIncrementSum alphaAND mu0 ≤ C1 * P.QIC mu0 := by
  obtain ⟨C1, hC1, h⟩ := InfoPotentialQIC.corollary_3_7
  exact ⟨C1, hC1, fun r ε _ P hP _ _ =>
    h Bool Bool Bool P hP mu0 mu0_isDist alphaAND alphaAND_isPosDefDensity⟩
