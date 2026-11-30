-- Prove2me | solution 1 for CommutativeRankNC.Approximation.lemma_5_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:23:09.386638+00:00
-- url     : https://prove2.me/submissions/8f0c7a5d-d6ac-4404-a4b2-cc5ada8f453f

import Theorems.hex_63.hex_96.Thm_CommutativeRankNC_Approximation_Aux_lemma_5_1_math
import Theorems.hex_79.hex_18.Thm_CommutativeRankNC_Approximation_Aux_lemma_5_1_circuit
open CommutativeRankNC.Approximation in
theorem solution (k : ℕ) (hk : 0 < k) :
    ∃ F : (N : ℕ) → BooleanCircuit N, BooleanNC 2 F ∧
      ∃ C d : ℕ, 0 < C ∧ ∀ m : ℕ,
        (directionFamily k m).card ≤ C * (m+2)^d ∧
        booleanEval (F m) (List.replicate m true) = directionTableCode k m ∧
        (∀ b ∈ directionFamily k m, ∀ i,
          (b i).num.natAbs ≤ k ∧ (b i).den ≤ k) ∧
        ∀ (n : ℕ) (B : Fin m → QMatrix n) (A : QMatrix n), A ∈ matrixSpace B →
          Nonempty (Normalization A) ∧ ∀ S : Normalization A,
            ∃ b ∈ directionFamily k m,
              beta k * ((genericJ S B k).rank : ℝ) ≤
                ((scalarJ S (pencilEval B b) k).rank : ℝ) := by
  obtain ⟨F, hF, hc⟩ := Aux.lemma_5_1_circuit k
  obtain ⟨C, d, hC, h⟩ := Aux.lemma_5_1_math k hk
  refine ⟨F, hF, C, d, hC, fun m => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h m
  exact ⟨h1, hc m, h2, h3⟩
