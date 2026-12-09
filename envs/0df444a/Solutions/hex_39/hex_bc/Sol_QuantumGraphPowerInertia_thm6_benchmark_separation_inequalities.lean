-- Prove2me | solution 1 for QuantumGraphPowerInertia.thm6_benchmark_separation_inequalities
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:35:06.366305+00:00
-- url     : https://prove2.me/submissions/1ef9c866-e9be-45ba-863a-2f2a88c8c64a

import Definitions.hex_fa.hex_5c.Def_QuantumGraphPowerInertiaCore_954B6R

open QuantumGraphPowerInertia

theorem solution :
    (4 < 5 ∧ 28 < 30 ∧ 56 < 74 ∧ 928 < 1093) ∧
    (2 < 4 ∧ 2 < 5 ∧ 4 < 6) := by
  decide
