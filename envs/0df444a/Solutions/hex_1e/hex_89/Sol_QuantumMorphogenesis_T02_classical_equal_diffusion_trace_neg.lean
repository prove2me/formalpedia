-- Prove2me | solution 1 for QuantumMorphogenesis.T02_classical_equal_diffusion_trace_neg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:18:04.061357+00:00
-- url     : https://prove2.me/submissions/b40b9f39-75f9-490f-8257-5040654b5aee

import Theorems.hex_33.hex_cb.Thm_QuantumMorphogenesis_mul_nonneg_int

open QuantumMorphogenesis

theorem solution (g1 g2 D k2 : Int)
    (htau : 0 < g1 + g2) (hD : 0 < D) (hk : 0 ≤ k2) :
    -(g1 + D * k2) - (g2 + D * k2) < 0 := by
  have p : 0 ≤ D * k2 := mul_nonneg_int (by omega) hk
  omega
