-- Prove2me | solution 1 for QuantumSpreadPT.thm3_k4_delta_negativity_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:03:19.394456+00:00
-- url     : https://prove2.me/submissions/e814a32c-fb7b-4ae8-ba74-98a1487b4485

import Definitions.hex_bd.hex_ac.Def_QuantumSpreadPhaseTransitionCore_9RJV71

open QuantumSpreadPT QuantumSpreadPT.ZG QuantumSpreadPT.ZQ

theorem solution (T D : Int)
    (hT1 : 58 ≤ T) (hT2 : T ≤ 60) (hD0 : 0 ≤ D) (hD1 : D ≤ 1) :
    10 * (T * T - 80 * T + 300) + (20 * T - 300) * D + 10 * D * D < 0 := by
  have hTsq : T * T ≤ 3600 := Int.mul_le_mul hT2 hT2 (by omega) (by omega)
  have hDT : (20 * T - 300) * D ≤ 900 := by
    have h1 : 20 * T - 300 ≤ 900 := by omega
    have h2 : (20 * T - 300) * D ≤ 900 * 1 := Int.mul_le_mul h1 hD1 hD0 (by omega)
    omega
  have hDsq : D * D ≤ 1 := Int.mul_le_mul hD1 hD1 hD0 (by omega)
  have h10D : 10 * D * D = 10 * (D * D) := Int.mul_assoc 10 D D
  omega
