-- Prove2me | solution 1 for QuantumCRNT.T24_L3_pure_coherent_S_hurwitz
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:39:48.47484+00:00
-- url     : https://prove2.me/submissions/b1c04836-df53-4b34-bb44-a8ab34cd79ac

import Theorems.hex_a3.hex_e2.Thm_QuantumCRNT_mul_pos_int

open QuantumCRNT

theorem solution (s : Int) (hs : 0 < s) :
    (2 * s) * (6 * (s * s)) - 2 * (2 * (s * s * s)) = 8 * (s * s * s) ∧
    0 < 8 * (s * s * s) := by
  have hs3 : 0 < s * s * s := mul_pos_int (mul_pos_int hs hs) hs
  have h1 : 2 * s * (6 * (s * s)) = 12 * (s * s * s) := by ac_rfl
  have h2 : 2 * (2 * (s * s * s)) = 4 * (s * s * s) := by ac_rfl
  refine ⟨?_, ?_⟩
  · rw [h1, h2]; omega
  · omega
