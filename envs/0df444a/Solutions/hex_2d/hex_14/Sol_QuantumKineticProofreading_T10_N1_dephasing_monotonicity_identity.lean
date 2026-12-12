-- Prove2me | solution 1 for QuantumKineticProofreading.T10_N1_dephasing_monotonicity_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:38:09.814225+00:00
-- url     : https://prove2.me/submissions/ab115b69-64ec-4f9d-86fe-e9327c08e99f

import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA

open QuantumKineticProofreading

theorem solution (p q Om g gphi1 gphi2 : Int) :
    n1DrivenNum p Om g gphi2 * n1DrivenDen p q Om g gphi1 -
    n1DrivenNum p Om g gphi1 * n1DrivenDen p q Om g gphi2 =
    (p * p * p) * q * g * (q - p) * (gphi2 - gphi1) * (q * (g * g) - 4 * (Om * Om) * p) := by
  unfold n1DrivenNum n1DrivenDen
  simp only [Int.mul_add, Int.mul_sub, Int.sub_mul,
             Int.mul_assoc, Int.mul_left_comm, Int.mul_comm, Int.reduceMul]
  omega
