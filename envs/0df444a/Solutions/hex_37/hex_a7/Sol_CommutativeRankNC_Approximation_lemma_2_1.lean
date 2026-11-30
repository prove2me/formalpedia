-- Prove2me | solution 1 for CommutativeRankNC.Approximation.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:23:09.365059+00:00
-- url     : https://prove2.me/submissions/b4fe4705-0629-47da-b4d5-0977d7ff5ec9

import Theorems.hex_71.hex_94.Thm_CommutativeRankNC_Approximation_Aux_lemma_2_1_algebra
import Theorems.hex_68.hex_82.Thm_CommutativeRankNC_Approximation_Aux_lemma_2_1_circuit
open CommutativeRankNC.Approximation in
theorem solution :
    ∃ F : (N : ℕ) → BooleanCircuit N, BooleanNC 2 F ∧
      ∀ m : ℕ, 2 ≤ m →
        (fieldPolynomial m).Monic ∧
        (fieldPolynomial m).natDegree = fieldDegree m ∧
        Irreducible (fieldPolynomial m) ∧
        (∀ a < fieldCard m, a ≠ 0 → fieldMul m a (fieldInv m a) = 1) ∧
        ∀ a < fieldCard m, ∀ b < fieldCard m,
          booleanEval (F (fieldInputCode m a b).length) (fieldInputCode m a b) =
            fieldOutputCode m a b := by
  obtain ⟨F, hF, hc⟩ := Aux.lemma_2_1_circuit
  refine ⟨F, hF, fun m hm => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := Aux.lemma_2_1_algebra m hm
  exact ⟨h1, h2, h3, h4, hc m hm⟩
