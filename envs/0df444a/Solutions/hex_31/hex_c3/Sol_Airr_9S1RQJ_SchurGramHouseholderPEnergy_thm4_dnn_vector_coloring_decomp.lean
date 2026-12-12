-- Prove2me | solution 1 for Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm4_dnn_vector_coloring_decomp
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:05:28.132718+00:00
-- url     : https://prove2.me/submissions/f45f2d6d-97d6-4a3e-9d4f-8b89e75ebee6

import Definitions.hex_8b.hex_0a.Def_SchurGramHouseholderPEnergy_9S1RQJ

open Airr_9S1RQJ.SchurGramHouseholderPEnergy Airr_9S1RQJ SchurGramHouseholderPEnergy

theorem solution (N D Q M_edge M_nonedge : Int)
    (_hD : 0 < D) (hDN : D < N) (hQ : 0 < Q)
    (hedge : (N - D) * M_edge ≤ -D * Q)
    (hnon : M_nonedge ≤ Q) :
    (N - D) * Q - (N - D) * Q = 0 ∧
    0 ≤ (N - D) * Q - N * Q - (N - D) * M_edge ∧
    0 ≤ (N - D) * Q - (N - D) * M_nonedge := by
  refine ⟨by omega, ?_, ?_⟩
  · have hsub : (N - D) * Q - N * Q = -D * Q := by
      rw [Int.sub_mul, Int.neg_mul]; omega
    omega
  · have h1 : 0 ≤ N - D := by omega
    have h2 : 0 ≤ Q - M_nonedge := by omega
    have h3 : 0 ≤ (N - D) * (Q - M_nonedge) := Int.mul_nonneg h1 h2
    rw [Int.mul_sub] at h3
    have _ := hQ
    omega
