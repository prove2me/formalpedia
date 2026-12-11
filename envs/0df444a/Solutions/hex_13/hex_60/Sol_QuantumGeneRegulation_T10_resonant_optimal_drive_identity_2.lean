-- Prove2me | solution 2 for QuantumGeneRegulation.T10_resonant_optimal_drive_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:04:59.482195+00:00
-- url     : https://prove2.me/submissions/294e7001-a8a3-4f28-9503-a600ef4312c8

import Theorems.hex_e8.hex_8d.Thm_QuantumGeneRegulation_T04_classical_finite_g_identity

open QuantumGeneRegulation

theorem solution (y u : Int) :
    (y + 1) * (y + u * u) - y * ((1 + u) * (1 + u)) = (y - u) * (y - u) :=
  T04_classical_finite_g_identity y u
